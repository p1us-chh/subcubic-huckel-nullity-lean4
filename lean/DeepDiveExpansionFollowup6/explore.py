"""Exact checks for Hückel nullities in one labelled cycle matroid per even ring size.

Run from the workspace root with uv run python lean/DeepDiveExpansion/explore.py --followup6.
"""

from collections import Counter
from functools import cache
from itertools import pairwise, product
from math import comb

import networkx as nx
from sympy import Matrix, QQ
from sympy.polys.matrices import DomainMatrix


# The path 0,...,6 visits every site. The chords make a theta graph with
# paths of length 2, 2 and 4 between the common endpoints 1 and 3.
INTERNAL = (*pairwise(range(7)), (0, 3), (1, 6))


def terminals(reverse):
    """Incoming and outgoing sites, in traversal order around the ring."""
    return (6, 0) if reverse else (0, 6)


def labelled_bonds(word):
    for i, reverse in enumerate(word):
        for a, b in INTERNAL:
            yield 7 * i + a, 7 * i + b
        j = (i + 1) % len(word)
        yield 7 * i + terminals(reverse)[1], 7 * j + terminals(word[j])[0]


def matching_count(graph):
    """Count perfect matchings by choosing the partner of the first remaining vertex."""
    neighbors = {v: sum(1 << w for w in graph[v]) for v in graph}

    @cache
    def count(mask):
        if not mask:
            return 1
        first_bit = mask & -mask
        rest = mask ^ first_bit
        choices = neighbors[first_bit.bit_length() - 1] & rest
        total = 0
        while choices:
            other_bit = choices & -choices
            choices ^= other_bit
            total += count(rest ^ other_bit)
        return total

    return count(sum(1 << v for v in graph))


def rational_rank(size, edges):
    entries = {}
    for a, b, value in edges:
        if value:
            entries[a, b] = entries.get((a, b), QQ.zero) + QQ(value)
            entries[b, a] = entries.get((b, a), QQ.zero) + QQ(value)
    return DomainMatrix.from_dok(entries, (size, size), QQ).rank()


def incidence_basis(order, bonds):
    """Canonical binary row space of the vertex/bond incidence matrix."""
    rows = [0] * order
    for j, (a, b) in enumerate(bonds):
        rows[a] ^= 1 << j
        rows[b] ^= 1 << j
    pivots = {}
    for row in rows:
        for p in sorted(pivots, reverse=True):
            if row & (1 << p):
                row ^= pivots[p]
        if row:
            p = row.bit_length() - 1
            for q in pivots:
                if pivots[q] & (1 << p):
                    pivots[q] ^= row
            pivots[p] = row
    return tuple(pivots[p] for p in sorted(pivots))


def tile_certificates():
    tile = nx.Graph(INTERNAL)
    majority, minority = (0, 2, 4, 6), (1, 3, 5)
    block = Matrix([[int(tile.has_edge(a, b)) for b in minority] for a in majority])
    kernel, = block.T.nullspace()
    kernel /= kernel[0]
    assert block[1:, :].det() == 2
    assert list(kernel) == [1, -1, 0, 0]
    modes = dict(zip(majority, map(int, kernel), strict=True))

    # A chosen external bond consumes its terminal. Each boundary matrix
    # entry is a fresh count on the remaining induced graph.
    transfers = []
    for reverse in (False, True):
        incoming, outgoing = terminals(reverse)
        transfer = Matrix(2, 2, lambda i, j: matching_count(tile.subgraph(
            set(tile) - ({incoming} if i else set()) - ({outgoing} if j else set())
        )))
        transfers.append(transfer)
    assert transfers[0] == transfers[1] == Matrix([[0, 2], [2, 0]])
    print(f"Tile minor = {block[1:, :].det()}, kernel on {majority} = {list(kernel)}, "
          f"matching transfers = {transfers[0].tolist()} in both orientations.")
    return modes, transfers[0]


def reduced_nullity(word, modes):
    # At the minority sites, the equations are block.T * x = 0.
    # At the majority sites, the three minority coordinates are uniquely
    # solvable exactly when the right hand side is orthogonal to the mode.
    n = len(word)
    bonds = []
    for i, reverse in enumerate(word):
        j = (i + 1) % n
        value = modes[terminals(reverse)[1]] * modes[terminals(word[j])[0]]
        bonds.append((i, j, value))
    return n - rational_rank(n, bonds)


def full_graph_checks(word, baseline, expected_nullity, expected_matchings):
    n = len(word)
    bonds = tuple(labelled_bonds(word))
    graph = nx.Graph(bonds)
    assert len(graph) == 7 * n and graph.number_of_edges() == len(bonds) == 9 * n
    assert max(dict(graph.degree()).values()) == 3
    assert nx.is_bipartite(graph) and nx.is_biconnected(graph)
    tour = [7 * i + v for i, reverse in enumerate(word)
            for v in (reversed(range(7)) if reverse else range(7))]
    assert len(set(tour)) == len(graph)
    assert all(graph.has_edge(a, b) for a, b in pairwise(tour + tour[:1]))
    assert incidence_basis(len(graph), bonds) == baseline
    assert matching_count(graph) == expected_matchings
    rank = rational_rank(len(graph), ((a, b, 1) for a, b in bonds))
    assert len(graph) - rank == expected_nullity
    return graph


def main():
    modes, transfer = tile_certificates()
    total_reduced = total_full = 0
    print("cells  orders_by_even_nullity  perfect_matchings  full_graphs")
    for k in range(1, 8):
        n = 2 * k
        matchings = int((transfer ** n).trace())
        assert matchings == 2 ** (n + 1)
        baseline = incidence_basis(7 * n, labelled_bonds((False,) * n))
        assert len(baseline) == 7 * n - 1
        histogram = Counter()
        audited = 0
        for word in product((False, True), repeat=n):
            eta = reduced_nullity(word, modes)
            assert eta == sum(a == b for a, b in zip(word, word[1:] + word[:1], strict=True))
            # Check every small orientation and a representative of every
            # realized nullity at each larger size against the full graph.
            if n <= 8 or eta not in histogram:
                graph = full_graph_checks(word, baseline, eta, matchings)
                if n == 2:
                    # Independent labelled simple-cycle check in the two-cell case.
                    labels = {frozenset(e): i for i, e in enumerate(labelled_bonds(word))}
                    circuits = {frozenset(labels[frozenset(e)] for e in pairwise(c + c[:1]))
                                for c in nx.simple_cycles(graph)}
                    if audited == 0:
                        first_circuits = circuits
                    assert circuits == first_circuits
                audited += 1
            histogram[eta] += 1
        assert histogram == {j: 2 * comb(n, j) for j in range(0, n + 1, 2)}
        total_reduced += sum(histogram.values())
        total_full += audited
        print(n, [histogram[j] for j in range(0, n + 1, 2)], matchings, audited, flush=True)
    print(f"Exact reduced ranks for {total_reduced} orientations; direct full graph, "
          f"rational rank, matching and cycle-space checks for {total_full}.")


if __name__ == "__main__":
    main()
