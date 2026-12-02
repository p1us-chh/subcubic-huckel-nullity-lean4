# Prior-art gate for SubcubicHuckelNullity

- **Status**: `FALSIFICATION_TARGET`
- **Domain**: Quantum chemistry and algebraic graph theory
- **Date checked**: 2026-12-02 (Asia/Shanghai)

## Question and scope

Can the matching deficiency, the maximum number of vertex-disjoint squares, and the number of simple cycles of every length determine the Hückel nullity of an open two-rail ladder? This is the working hypothesis tested here. A ladder of span $s$ has two path rails of $s$ edges each, rungs at both ends, and an arbitrary subset of interior rungs. Every edge has weight one. The target proposes a counterexample at span 13 and asserts that cycle counts alone determine nullity at every smaller span. The minimum is over this specified family.

## Literature and search log

The searches covered *Hückel nullity*, *zero eigenvalue multiplicity*, *nonbonding molecular orbitals*, *singular molecular graphs*, *matching deficiency*, *Kekulé structures*, *algebraic structure count*, *linear phenylenes*, *cycle length distribution*, *homometric point sets*, and the *turnpike problem*. Web queries included `"ladder" "homometric" adjacency spectrum nullity`, `"cycle length distribution" graphs cycle polynomial Kekulé`, the first witness's exact rung coordinates, and searches with Gutman, Cvetković, Fiorini and Sciriha. MathOverflow searches on homometry led to distance-reconstruction questions. Google Scholar's direct interface returned a verification page. The journal articles and preprints below were accessible through web or publisher indexes. [MathOverflow distance-reconstruction discussion](https://mathoverflow.net/questions/224025/a-property-implying-co-circularity)

| Source | Calls to `uv run python scripts/novelty_probe.py` | Outcome |
| --- | --- | --- |
| arXiv | `arxiv nullity "matching number" --max 5`, `arxiv "molecular graphs" nullity --max 3` | Related work on trees, signed graphs, permanental nullity and molecular conduction. |
| arXiv | `arxiv homometric ladder nullity --max 5`, `arxiv "cycle length distribution" ladder --max 3`, `arxiv homometric "point sets" --max 4` | The first two conjunctions returned zero entries. The third returned Grimm and Baake's paper on homometry. |
| Zenodo | `zenodo homometric ladder nullity --max 3`, `zenodo "graph nullity" matching --max 3` | Both completed searches returned zero records. Some earlier calls timed out. The CERN Zenodo DOI index at DataCite also returned zero for both queries. Its broader `homometric AND ladder` query returned two DOI records for the same pitch-class study. [DataCite query](https://api.datacite.org/dois?client-id=cern.zenodo&query=homometric%20AND%20ladder) |

### Closest results

- Cvetković and Gutman studied zero multiplicity in bipartite graphs in 1972. Cvetković, Gutman and Trinajstić related the graph spectrum to molecular orbitals. Fiorini, Gutman and Sciriha determined extremal tree nullities under degree constraints. [Cvetković's bibliography](https://www.mi.sanu.ac.rs/novi_sajt/publications/data/autoreferati_cvetkovic.pdf#page=15) · [Graph Theory and Molecular Orbitals II](https://hrcak.srce.hr/file/290514) · [Trees with maximum nullity](https://doi.org/10.1016/j.laa.2004.10.024)
- Tam and Huang revisited the bounds $n-2\nu-c\leq\eta\leq n-2\nu+2c$ in terms of the cyclomatic number $c$. Jaume, Molina and Pastine proved rank $2\nu$ for bipartite graphs free of cycles of length divisible by four. The proposed examples both have $n=28$, $\nu=14$, $c=7$, and four squares. Both nullities satisfy the published bounds. [Tam and Huang](https://doi.org/10.1016/j.laa.2017.08.024) · [Jaume, Molina and Pastine](https://arxiv.org/abs/1810.05802)
- Gutman's algebraic structure count for linear phenylenes provides a determinant-based test for singularity in fused-ring families. A determinant can distinguish two specified graphs. The question here asks for the first span where identical cycle counts allow opposite singularity outcomes. [Gutman, Algebraic structure count of linear phenylenes](https://nopr.niscpr.res.in/bitstream/123456789/43819/1/IJCA%2032A%284%29%20281-284.pdf)
- Rosenblatt and Seymour studied point sets with the same difference multiset. Grimm and Baake studied the associated inverse problem. The OEIS entry discussed below even enumerates homometric pairs by diameter. These sources supply the geometric part of the search. None of the retrieved statements attaches a ladder adjacency rank to those pairs or gives the first diameter at which their nullities differ. [Rosenblatt and Seymour](https://doi.org/10.1137/0603035) · [Grimm and Baake](https://arxiv.org/abs/0808.0094)

## Exact computation and OEIS fingerprint

Run `uv run python lean/SubcubicHuckelNullity/explore.py`. Across each cut between the extreme columns of a simple cycle, the cycle uses a positive even number of edges. Only the two rail edges cross that cut. Both are forced, so the two extreme rungs specify the cycle uniquely. Two rungs at distance $d>0$ therefore give one cycle of length $2d+2$, including when interior rungs chord the cycle.

The script enumerated every interior rung subset. Reflection of both rails is a graph isomorphism. Through span 13 it checked all 4,223 representatives up to reflection, including span zero. For each, NetworkX enumerated the undirected simple cycles and checked a perfect matching, connectivity, bipartiteness and the degree bound. SymPy computed the rank of the full adjacency matrix over `QQ`.

An independent integer check used the symmetric rail block. With $r_i$ the rung indicator, its leading determinants satisfy $D_{-1}=0$, $D_0=1$, and $D_{i+1}=r_iD_i-D_{i-1}$ for columns $i=0,\ldots,s$. Its kernel has dimension at most one because its first coordinate determines the rest. Alternating coordinate signs conjugate the antisymmetric block to the negative of the symmetric block. Thus the predicted nullity is two exactly when $D_{s+1}=0$, and zero otherwise. The direct graph computations agreed throughout the audited range.

| Rung columns at span 13 | Rational rank | Nullity | Maximum matching | Largest packing of squares |
| --- | ---: | ---: | ---: | ---: |
| 0, 1, 3, 4, 7, 8, 9, 13 | 28 | 0 | 14 | 3 |
| 0, 1, 5, 6, 7, 9, 10, 13 | 26 | 2 | 14 | 3 |

At lengths $4,6,\ldots,28$ their common cycle counts are `4,2,3,4,3,3,2,2,2,1,0,1,1`. Each has 34 edges. The four squares begin at columns `0,3,7,8` and `0,5,6,9`, respectively. In either case exactly one pair overlaps. A separate Z3 search imposed all 13 pair-distance multiplicities and both end rungs. It found precisely the two displayed rung sets and their reflections, then returned `unsat` for any further realization.

Let $a(s)$ count unordered pairs of reflection classes with identical cycle profiles and unequal nullities. Let $h(s)$ count all unordered pairs of distinct reflection classes with identical profiles.

| Span | 1–10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $h(s)$ | all 0 | 2 | 6 | 12 | 16 | 37 | 55 | 106 |
| $a(s)$ | all 0 | 0 | 0 | 1 | 1 | 6 | 5 | 8 |

- The `oeis 2,6,12,16,37,55,106` control returned **A401047**, with exactly the same reflection convention and counts. Its first ambiguous point sets occur at span 11. All eight ambiguous pairs at spans 11 and 12 have equal ladder nullities. [OEIS A401047](https://oeis.org/A401047)
- The probe queried the full $a(1),\ldots,a(17)$, its termwise shift by −1, and its first differences. OEIS returned HTTP 200 with JSON `null` on all three, confirmed directly. The local probe raises an `AttributeError` on that response. The shorter difference query `oeis 0,0,1,0,5,-1,3` returned two unrelated entries on quadrilaterals and integer partitions. A further query on the counts of singular **oriented** rung patterns, `oeis 1,0,1,2,1,9,5,26,34,70,158,231,583`, also returned `null`. [OEIS A397447](https://oeis.org/A397447) · [OEIS A352269](https://oeis.org/A352269)

## Formal libraries and open-problem repositories

- The Mathlib probe `mathlib '(?i)homometric|turnpike|rung.?ladder|[Hh][uü]ckel'` returned zero source lines. Positive controls `mathlib 'def (adjMatrix|rank|IsPerfectMatching)\b'` and `mathlib 'def (copyCount|cycleGraph)\b'` located the definitions used in Lean 4.36. The target uses Mathlib's unlabelled cycle-subgraph counts and the rank of its rational adjacency matrix directly.
- Source searches of 2,218 Lean files in DeepMind's `formal-conjectures` and 1,710 in PhysLean (now Physlib) found no occurrences of homometry, turnpike, Hückel, Kekulé, cyclobutadiene, rung ladders, or “cycle length distribution” under the searched spellings. [formal-conjectures snapshot](https://github.com/google-deepmind/formal-conjectures/tree/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5) · [Physlib snapshot](https://github.com/leanprover-community/physlib/tree/74dc1613b0d09d41deea6675c12799c51872b503)
- A site-restricted Erdős Problems search found questions about attainable cycle lengths and chromatic number, including problem 58. A search of the companion database's metadata also found no homometry or Hückel entry. [Erdős problem 58](https://www.erdosproblems.com/latex/58) · [Community database](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml)

## Verdict

The searched sources yielded the homometric-pair enumeration and the earlier nullity theorems. I found no prior statement of the span-13 threshold for these molecular ladders. The proposed contribution is the sharp counterexample with equal full cycle counts, zero matching deficiency, and equal square packing. The enumeration supplies Phase A evidence. The target and its minimality remain to be proved in Lean in Phase B.
