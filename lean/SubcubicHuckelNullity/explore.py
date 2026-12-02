"""Find the first open two-rail ladders with identical cycle counts and unequal nullities.

Run with uv run python lean/SubcubicHuckelNullity/explore.py.
Span counts rail edges, so span s means 2(s+1) vertices. Both end rungs are compulsory.
"""

from collections import Counter, defaultdict
from itertools import combinations

import networkx as nx
from sympy import QQ
from sympy.polys.matrices import DomainMatrix
import z3


def reflection(rungs):
    return tuple(rungs[-1] - i for i in reversed(rungs))


def patterns(span):
    if span == 0:
        yield (0,)
        return
    for mask in range(1 << (span - 1)):
        yield (0, *(i for i in range(1, span) if mask & (1 << (i - 1))), span)


def distance_profile(rungs):
    """Entry d-1 counts pairs of rungs at positive distance d."""
    mask = sum(1 << i for i in rungs)
    return tuple((mask & (mask >> d)).bit_count() for d in range(1, rungs[-1] + 1))


def transfer_nullity(rungs):
    """The symmetric rail block has diagonal 1 on rungs and off-diagonal 1.

    The antisymmetric block is conjugate to its negative by alternating signs.
    Each block's kernel has dimension at most one by the row recurrence.
    """
    rung_set = set(rungs)
    previous, current = 0, 1
    for i in range(rungs[-1] + 1):
        previous, current = current, int(i in rung_set) * current - previous
    return 2 * int(current == 0)


def graph_data(rungs):
    """Compute invariants independently from graph edges and the full rational matrix."""
    columns = rungs[-1] + 1
    order = 2 * columns
    graph = nx.Graph()
    for start in (0, columns):
        nx.add_path(graph, range(start, start + columns))
    graph.add_edges_from((i, columns + i) for i in rungs)
    entries = {(v, w): QQ.one for v in graph for w in graph[v]}
    rank = DomainMatrix.from_dok(entries, (order, order), QQ).rank()
    cycles = list(nx.simple_cycles(graph))
    counts = Counter(map(len, cycles))
    matching = nx.max_weight_matching(graph, maxcardinality=True)
    assert nx.is_connected(graph) and nx.is_bipartite(graph)
    assert max(dict(graph.degree()).values()) <= 3
    assert nx.is_perfect_matching(graph, matching)
    return rank, counts, cycles, matching


def square_packing(cycles):
    squares = [set(c) for c in cycles if len(c) == 4]
    for k in range(len(squares), 0, -1):
        if any(len(set.union(*family)) == 4 * k for family in combinations(squares, k)):
            return k
    return 0


def solve_distance_profile(profile):
    """Enumerate every oriented pattern realizing this profile using Boolean constraints."""
    columns = len(profile) + 1
    rung = [z3.Bool(f"r_{i}") for i in range(columns)]
    solver = z3.Solver()
    solver.add(rung[0], rung[-1])
    for d, count in enumerate(profile, start=1):
        pairs = [(z3.And(rung[i], rung[i + d]), 1) for i in range(columns - d)]
        solver.add(z3.PbEq(pairs, count))
    solutions = set()
    while (status := solver.check()) == z3.sat:
        model = solver.model()
        values = [model.eval(r, model_completion=True) for r in rung]
        solutions.add(tuple(i for i, value in enumerate(values) if z3.is_true(value)))
        solver.add(z3.Or([r != value for r, value in zip(rung, values, strict=True)]))
    assert status == z3.unsat
    return solutions


def main():
    first_split = None
    audited = 0
    print("span  patterns  singular  homometric_pairs  unequal_nullity_pairs", flush=True)
    for span in range(18):
        groups = defaultdict(list)
        total = singular = 0
        for rungs in patterns(span):
            total += 1
            eta = transfer_nullity(rungs)
            singular += int(eta > 0)
            if rungs > reflection(rungs):
                continue
            profile = distance_profile(rungs)
            if span <= 13:
                rank, counts, _, _ = graph_data(rungs)
                predicted = {2 * d + 2: c for d, c in enumerate(profile, 1) if c}
                assert counts == predicted, (rungs, counts, predicted)
                assert 2 * (span + 1) - rank == eta, (rungs, rank, eta)
                audited += 1
            groups[profile].append((eta, rungs))
        pairs = splits = 0
        for group in groups.values():
            for a, b in combinations(group, 2):
                pairs += 1
                if a[0] != b[0]:
                    splits += 1
                    if first_split is None:
                        first_split = sorted((a, b))
        print(f"{span:4} {total:9} {singular:9} {pairs:17} {splits:20}", flush=True)

    assert first_split is not None
    full, singular = (rungs for _, rungs in first_split)
    assert full[-1] == singular[-1] == 13
    print(f"Direct graph and rational-rank checks through span 13: {audited} representatives")
    for rungs in (full, singular):
        rank, counts, cycles, matching = graph_data(rungs)
        print(f"rungs={rungs}, rank_Q={rank}, matching={len(matching)}, "
              f"max disjoint squares={square_packing(cycles)}")
        print(f"cycles by length: {sorted(counts.items())}")
    solutions = solve_distance_profile(distance_profile(full))
    assert solutions == {full, reflection(full), singular, reflection(singular)}
    print(f"Z3 found exactly {len(solutions)} oriented realizations of this cycle profile.")


if __name__ == "__main__":
    main()
