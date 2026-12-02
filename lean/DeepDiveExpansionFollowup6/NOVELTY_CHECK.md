# Hückel nullities in a single cycle matroid with a fixed Kekulé count

- **Status**: `OPEN_REFINEMENT`
- **Domain** — Algebraic graph theory and mathematical quantum chemistry
- **Date checked** — 2026-12-02, Asia/Shanghai

## Proposed result

For every even \(n\ge2\), arrange \(n\) copies of the seven-vertex theta graph \(\Theta(2,2,4)\) in a ring. Each cell has two distinct terminals and can be reversed independently. The resulting simple graphs on \(7n\) vertices are bipartite and Hamiltonian, have maximum degree three, and have exactly \(2^{n+1}\) perfect matchings each. Their binary cycle spaces agree under the same labels on all \(9n\) bonds. In particular, every simple cycle has the same edge set under this identification, since simple cycles are the minimal nonempty even edge sets. [Definitions](Defs.lean) · [Lean target](Target.lean)

For an orientation word \(w\), the proposed rational adjacency nullity is the number of equal adjacent bits, including the last-to-first comparison. Every even nullity \(j\) from zero to \(n\) occurs, with exactly \(2\binom{n}{j}\) **labelled words** giving that value. These multiplicities count orientations of the indexed cells. Distinct nullities in particular give nonisomorphic graphs. At \(n=4\), for example, two words give nullity zero, twelve give two, and two give four. All sixteen graphs have 32 perfect matchings.

The five original wins covered seven-fermion chiral lines, the rank-four fermion minimum, parity-tapered Majorana weights, Hückel nullity and Robinson multipliers. Subsequent wins already gave a two-parameter chiral classification, arbitrary-rank anomaly bounds, a labelled Majorana budget criterion and rational SOS lengths. I selected the Hückel result because its single 28-vertex pair suggested a stronger inverse problem. Here the separation grows linearly in the number of vertices, survives fixing all labelled circuits and the full perfect-matching count, and admits an exact distribution. The earlier open ladders have nullity at most two. [Marathon outcomes](../../runs/MARATHON_REPORT.md) · [Earlier ladder target](../SubcubicHuckelNullity/Target.lean) · [Ladder nullity recurrence](../SubcubicHuckelNullity/NOVELTY_CHECK.md)

## Closest prior art

| Source | What it establishes |
| --- | --- |
| Whitney's 2-isomorphism theorem, as used by Fomin and Golovach | Whitney switches preserve labelled circuits. Fomin and Golovach study the number of switches between two representations. Cycle preservation itself is classical. [Paper](https://arxiv.org/abs/2006.13684) |
| Hein van der Holst, *On the maximum positive semi-definite nullity and the cycle matroid of graphs* | The maximum over positive-semidefinite matrices with prescribed graph pattern, corrected by the component count, is a cycle-matroid invariant. The matrix used here is fixed by the graph, with zero diagonal and unit bond entries. [Paper](https://pure.tue.nl/ws/portalfiles/portal/2993359/Metis226444.pdf) |
| Ivan Gutman, *A Method for Enumeration of the Algebraic Structure Count of Non-Branched Cata-Condensed Molecules* | Gives recursions for signed Kekulé counts in annelated chains. Its equation (2) relates the signed count to the adjacency determinant for alternant graphs. Signed cancellation can already explain singularity in a graph possessing perfect matchings. [Paper](https://hrcak.srce.hr/file/289582) |
| Jaume, Molina and Pastine, *On the null structure of bipartite graphs without cycles of length a multiple of 4* | Relates the null space to matching structure in the stated class. Each cell here contains a square. Related work on kernel and noncore vertices studies how vertex identification affects the zero eigenspace. [Bipartite null structure](https://arxiv.org/abs/1810.05802) · [Coalescence of singular graphs](https://periodicos.uem.br/ojs/index.php/BSocParanMat/article/download/79934/751375161868/) |

## Searches

Searches crossed *Whitney switch / twist / 2-isomorphism*, *graphic matroid / labelled circuits / binary cycle space*, *adjacency nullity / nonbonding orbital / singular molecular graph*, *perfect matching / Kekulé or algebraic structure count*, and *theta ring / bicyclo[3.1.1]heptane skeleton / cyclic molecular chain*. All four modes below used `uv run python scripts/novelty_probe.py` from the workspace root.

- **arXiv.** The script's Atom endpoint returned HTTP 403 for `"Whitney twist" nullity`, `"cycle matroid" "adjacency nullity"`, `"theta graph" "perfect matchings" nullity`, `"molecular graphs" nullity`, `"Whitney switches"` and `"cycle matroid" "positive semi-definite nullity"`. An HTTPS Atom retry also returned 403. The official advanced-search HTML interface completed the strict conjunctive searches. The first three and `"Kekulé structures" "cycle matroid"` returned zero. The molecular-graphs query returned *Singular graphs* and *On graphs isomorphic with their conduction graph*. Positive controls recovered Fomin–Golovach and Jaume–Molina–Pastine. [Official joint search](https://arxiv.org/search/advanced?advanced=&terms-0-operator=AND&terms-0-field=all&terms-0-term=%22cycle+matroid%22&terms-1-operator=AND&terms-1-field=all&terms-1-term=%22adjacency+nullity%22&date-filter_by=all_dates) · [Singular graphs](https://arxiv.org/abs/1806.07786) · [Conduction graphs](https://arxiv.org/abs/2409.13518)
- **Zenodo.** `"cycle matroid" "adjacency nullity"`, `"Whitney twist" "perfect matching"`, `"Whitney switches"`, `"theta graph" nullity` and `"molecular graphs" nullity` each returned zero records. The broader `"perfect matchings" bipartite` returned 19, including Wynn Swe's work on lattice graphs and matching applications. [Zenodo control record](https://zenodo.org/records/3545503)
- **Mathlib.** In v4.36.0 the probes `(?i)Whitney.{0,25}(twist|flip|isomorph)|H[uü]ckel|Kekul[eé]|homometric` and `(?i)(cycleMatroid|cycleSpace|graphicMatroid)` returned zero lines. A control for `def (adjMatrix|IsHamiltonian|IsPerfectMatching)\b` returned seven lines, including the graph definitions used in the target. [Mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph)
- **Problem repositories and web.** A case-insensitive search for Whitney twists/switches, Hückel, Kekulé, adjacency nullity, homometry, core-forbidden vertices and nonbonding orbitals found zero matching files among 2,218 Formal Conjectures and 1,715 PhysLean/Physlib Lean sources, and zero matches in the Erdős catalog metadata (1,221 entries). The live Erdős search for *Hückel nullity* returned no results. Both MathOverflow searches, `Whitney twist adjacency nullity` and `cycle matroid perfect matching nullity`, returned zero items. The Scholar query supplied no extractable titles. Web searches by subject and author located the primary papers above. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5) · [Physlib](https://github.com/leanprover-community/physlib/tree/511abd50fc240ebc93c830ef811c461f628e6d45) · [Erdős catalog](https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml) · [Live search](https://www.erdosproblems.com/search/H%C3%BCckel%20nullity)

## Exact mathematical reduction

Each cell is the path \(0,1,\ldots,6\) with chords \(03\) and \(16\). Its terminals are 0 and 6. Connecting outgoing to incoming terminals gives a spanning cycle by traversing each path in the indicated direction. Alternating the local two-coloring from cell to cell gives a bipartition even across the closing bond. At two cells, the two connectors have distinct endpoints. In an even-degree edge set the number of selected connectors at each cell is even, so both or neither are used there. Exchanging ports therefore preserves the degree parity at every site of that cell. This proves labelled cycle-space invariance for arbitrary edge subsets.

In a perfect matching exactly one connector touches each cell, by parity of its seven vertices. The cycle of cells has two alternating choices, including the two distinct single-connector choices when \(n=2\). Deleting site 0 leaves a hexagon with two matchings. Deleting site 6 leaves a forced bond and a square, again with two matchings. The local choices are independent, giving \(2^{n+1}\).

Order the local majority sites as \((0,2,4,6)\) and minority sites as \((1,3,5)\). The internal biadjacency matrix is

\[
B=\begin{pmatrix}1&1&0\\1&1&0\\0&1&1\\1&0&1\end{pmatrix}.
\]

Deleting the first row gives determinant 2. Thus \(\ker B^T=\mathbb Qz\) with \(z=(1,-1,0,0)^T\). Write \(B_*\) for the block diagonal of the cells, \(Z\) for their separate copies of \(z\), and \(D\) for connector adjacency on the majority sites. In a zero mode with majority coordinates \(x\) and minority coordinates \(y\), the minority equations force \(x=Zt\). The remaining equations \(B_*y=-DZt\) have a unique solution precisely when \(Z^TDZt=0\), since \(\operatorname{im}B_*=(\ker B_*^T)^\perp\). Thus the full rational kernel is linearly isomorphic to the kernel of this \(n\)-by-\(n\) matrix.

Only site 0 has nonzero amplitude among the two terminals. Consequently the reduced matrix is the adjacency of the disjoint bonds at transitions \(1\to0\). Each such bond consumes two independent coordinates. A cyclic word has equally many transitions in either direction, so the nullity equals the number of agreements. Any specified even set of changes determines exactly two cyclic words, by choosing the initial bit. This yields the binomial multiplicities.

## Solver and OEIS fingerprints

Run `uv run python lean/DeepDiveExpansion/explore.py --followup6`. SymPy checked the local kernel, the nonsingular minor and all 21,844 reduced rational ranks for \(n=2,4,\ldots,14\). For all orientations through eight cells and one representative of every nullity at ten, twelve and fourteen cells, independent full-graph computations checked the rational adjacency rank, the perfect-matching count by vertex removal, the binary incidence row space, the spanning tour, bipartiteness, biconnectivity and degrees. That is 361 full graphs through 98 vertices. Direct enumeration also compared labelled simple-cycle sets for all four two-cell words. Lean independently checks a nonzero rational kernel vector for the uniform two-cell ring and proves the alternating ring has nullity zero. It also checks a spanning matching, a common cycle and a single bond outside the cycle space. [Exact solver](explore.py) · [Lean sanity checks](SanityCheck.lean)

For \(k=1,\ldots,7\), put \(n=2k\). Each displayed fingerprint was submitted to the OEIS probe after the exact calculation.

| Quantity | Values | Values minus one | First differences |
| --- | --- | --- | --- |
| Minimum nullity | `0,0,0,0,0,0,0` | `-1,-1,-1,-1,-1,-1,-1` | `0,0,0,0,0,0` |
| Maximum nullity | `2,4,6,8,10,12,14` | `1,3,5,7,9,11,13` | `2,2,2,2,2,2` |
| Perfect matchings | `8,32,128,512,2048,8192,32768` | `7,31,127,511,2047,8191,32767` | `24,96,384,1536,6144,24576` |
| Labelled population at \(2\lfloor k/2\rfloor\) | `2,12,30,140,420,1848,6006` | `1,11,29,139,419,1847,6005` | `10,18,110,280,1428,4158` |

OEIS identified the even and odd progressions, the powers \(2^{2k+1}\), their shift and their differences. Constant strings gave many coincidences. For all three population queries the JSON endpoint returned HTTP 200 with `null`, which the script failed to parse. The official text endpoint independently returned “No results” for each. The binomial coefficients and progressions themselves are familiar. [Even numbers](https://oeis.org/A005843) · [Odd numbers](https://oeis.org/A005408) · [Matching counts](https://oeis.org/A004171) · [Shift](https://oeis.org/A083420) · [Differences](https://oeis.org/A002023) · [Population](https://oeis.org/search?fmt=text&q=2,12,30,140,420,1848,6006) · [Shifted population](https://oeis.org/search?fmt=text&q=1,11,29,139,419,1847,6005) · [Population differences](https://oeis.org/search?fmt=text&q=10,18,110,280,1428,4158)

## Verdict

I found no retrieved source establishing the exact unweighted adjacency-nullity distribution in this Hamiltonian subcubic family while fixing both the labelled cycle matroid and the perfect-matching count. That joint statement is the open refinement. The exact reductions and finite computations support the formulation. Its universal Lean proof is reserved for Phase B.
