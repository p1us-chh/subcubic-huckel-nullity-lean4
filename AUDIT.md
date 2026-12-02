# Audit of the ladder and theta-ring theorems

**Haohe Chen · 2 December 2026.** This audit covers the two numbered theorems of *Hückel Nullity at Fixed Cycle Data in End-Rung Ladders and Oriented Theta Rings*. The two `Defs.lean` files determine the meanings of the invariants. The two `Target.lean` files determine the quantifiers. Each `Verify.lean` checks an inhabitant of the corresponding target and asks Lean to print its axiom dependencies.

## Theorem correspondence

| Paper | Target in the source | Inhabitant in the proof | Theorem checked by the verifier |
| --- | --- | --- | --- |
| Theorem 1, both clauses | `SubcubicHuckelNullity.SubcubicHuckelNullityTarget` in [Target.lean](lean/SubcubicHuckelNullity/Target.lean#L12) | `SubcubicHuckelNullity.solution` in [Proof.lean](lean/SubcubicHuckelNullity/Proof.lean#L726) | `subcubichuckelnullity_verified` in [Verify.lean](lean/SubcubicHuckelNullity/Verify.lean#L6) |
| Theorem 2, all three clauses | `DeepDiveExpansionFollowup6.DeepDiveExpansionFollowup6Target` in [Target.lean](lean/DeepDiveExpansionFollowup6/Target.lean#L15) | `DeepDiveExpansionFollowup6.solution` in [Proof.lean](lean/DeepDiveExpansionFollowup6/Proof.lean#L787) | `deepdiveexpansionfollowup6_verified` in [Verify.lean](lean/DeepDiveExpansionFollowup6/Verify.lean#L6) |

The following are the exact hypotheses and conclusions of each clause. Private helpers are named as written in their respective `Proof.lean` files. The article also typesets both target declarations directly from the release sources.

| Clause | Quantifiers and hypotheses | Conclusion and source of the proof |
| --- | --- | --- |
| 1(i), existence | There exist `P Q : Ladder 13`. Both have vertex type `Bool × Fin 14`, two path rails, both end rungs and a chosen subset of interior rungs. | Each graph is connected, has maximum degree at most 3 and has a spanning perfect matching. `SameCycleCounts P.graph Q.graph` holds. For **each** graph, 3 is the greatest `k` for which it packs `k` squares. The nullities of `P` and `Q` are 0 and 2 in that order. The terms `fullRank` and `deficient` supply the witnesses in [threshold_witness](lean/SubcubicHuckelNullity/Proof.lean#L613). |
| 1(ii), lower bound | For every `span : ℕ` with `span < 13` and all `P Q : Ladder span`, the sole additional hypothesis is `SameCycleCounts P.graph Q.graph`. At span zero the end columns coincide. | The two rational adjacency nullities are equal. There is no matching or packing premise. The finite check includes every legal rung mask at each common span from 0 through 12. [`checked_spans` and `below_threshold`](lean/SubcubicHuckelNullity/Proof.lean#L715) |
| 2(i), individual graph | For every `n : ℕ`, `2 ≤ n` and `Even n`, for every `w : Fin n → Bool`. Sites are `Fin n × Fin 7` and bond labels are `Fin n × Fin 9`. | `bond w` is injective and its range equals the graph's entire edge set as unordered pairs. The graph is bipartite and Hamiltonian, has maximum degree **equal to** 3, has `2 ^ (n + 1)` perfect matchings, and has rational adjacency nullity `agreements w`. The proof assembles `bonds_injective`, `edges_ring`, `bipartite`, `hamiltonian`, `max_degree`, `match_count` and `nullity`. [Assembly](lean/DeepDiveExpansionFollowup6/Proof.lean#L787) |
| 2(ii), common labelled binary cycle space | The same even `n ≥ 2`, all `w w' : Orientation n`, and **every** `S : Finset (BondLabel n)`. Both graphs use the very same label set. | `InCycleSpace w S ↔ InCycleSpace w' S`. The predicate tests for even degree at every site of the spanning graph on the chosen labels. The identity on labels thus preserves every support, including disconnected ones and the empty set. [cycle_space](lean/DeepDiveExpansionFollowup6/Proof.lean#L214) |
| 2(iii), population | The same even `n ≥ 2` and every `j : ℕ`, including `j > n`. The index 0 and cyclic direction are fixed, and the bit at index 0 can take either value. | `population n j = if Even j then 2 * n.choose j else 0`. The binomial coefficient vanishes for `j > n`. The population counts words before any quotient by cell relabelling or graph isomorphism. [population_count](lean/DeepDiveExpansionFollowup6/Proof.lean#L775) |

### Conventions that affect the claims

- `huckelNullity` is the number of vertices minus the rank of `G.adjMatrix ℚ` for a finite simple graph with decidable adjacency. All bonds have weight one and the diagonal is zero. Equality with real adjacency nullity follows because a rational minor is nonzero over ℚ exactly when it is nonzero over ℝ. The target uses ℚ throughout. [Ladder definitions](lean/SubcubicHuckelNullity/Defs.lean#L39)
- `SameCycleCounts` tests Mathlib's `copyCount (cycleGraph k)` for every natural `k ≥ 3`. It counts distinct subgraphs, so chords outside the selected edge set are allowed. `PacksSquares` uses subgraphs isomorphic to `cycleGraph 4` with pairwise disjoint vertex sets. A spanning perfect matching gives deficiency `card(V) − 2ν = 0` by covering every vertex. The lower bound concerns the specified end-rung ladders at a common span. [Cycle and packing predicates](lean/SubcubicHuckelNullity/Defs.lean#L49)
- `kekuleCount` counts the subtype of actual perfect-matching subgraphs. Equality of this cardinality is the matching conclusion for the rings. Equality of cycle-space supports also identifies simple circuits, by the elementary characterization as inclusion-minimal nonempty even edge sets. The formal target states the support equivalence itself. [Ring definitions](lean/DeepDiveExpansionFollowup6/Defs.lean#L45)

## Certificates and independent checks

For the ladders the two rung sets are `{0,1,3,4,7,8,9,13}` and `{0,1,5,6,7,9,10,13}`. Their positive-distance multiplicities are `(4,2,3,4,3,3,2,2,2,1,0,1,1)`. Separation `d` gives a cycle of length `2d+2`. Each graph has four squares. Three disjoint squares start at `(0,3,7)` and `(0,5,9)` respectively. Three vertices on one rail, in columns `(0,3,8)` and `(0,6,9)` respectively, meet every square. The rational ranks are 28 and 26. The article's normalized transfer coefficient `q_i` is the Lean integer `weight (rung L) (i+1)` for `i ≥ 0`. The terminal value is taken at `i = span+1`. [Cycle count](lean/SubcubicHuckelNullity/Proof.lean#L325), [nullity formula](lean/SubcubicHuckelNullity/Proof.lean#L506), [witness certificates](lean/SubcubicHuckelNullity/Proof.lean#L613)

For the rings, the seven local coordinates of a zero mode have the form `(t,−v/2,−t,v/2,0,−v/2,0)`. Here `v` is the amplitude across the external bond at site 6, and the external amplitude across the bond at site 0 must vanish. This is a rational row calculation. Restriction and extension give a linear bijection with the free site-0 amplitudes. A separate bijection between the free cells and the cyclic agreements gives the dimension. Perfect matchings are in bijection with two alternating connector choices times one binary choice per cell. [Local kernel](lean/DeepDiveExpansionFollowup6/Proof.lean#L590), [free-cell bijection](lean/DeepDiveExpansionFollowup6/Proof.lean#L633), [rank–nullity](lean/DeepDiveExpansionFollowup6/Proof.lean#L738), [matching count](lean/DeepDiveExpansionFollowup6/Proof.lean#L457)

Both packaged `explore.py` programs ran to completion with Python 3.13.16, NetworkX 3.7, SymPy 1.14.0 and Z3 5.4.1. The ladder program compared actual cycles and full rational ranks for 4,223 reflection representatives through span 13. Its count of distinct homometric pairs at spans 11, 12 and 13 was 2, 6 and 12, with 0, 0 and 1 unequal-nullity pairs. The ring program tested 21,844 reduced ranks through 14 cells and checked 361 full graphs. These are independent computational checks. Lean's ladder bound uses all 4,096 admissible masks **across spans 0 through 12**, and its ring theorem quantifies over every even size. The historical ring log names a workspace-level launcher. The standalone entry point is the packaged script itself. [Ladder program](lean/SubcubicHuckelNullity/explore.py), [ring program](lean/DeepDiveExpansionFollowup6/explore.py)

The factorization in the paper is a separate certificate for the displayed witnesses. Expanding the two products gives precisely the two rung polynomials. Reversing one factor preserves the coefficients of their autocorrelations. The Lean proof verifies the distance counts directly in `witnesses_cycles`. The witness edge count also gives cyclomatic number 7, placing both graphs at the same parameters in the nullity bounds of Tam and Huang. [Formal distance check](lean/SubcubicHuckelNullity/Proof.lean#L542), [Tam and Huang](https://doi.org/10.1016/j.laa.2017.08.024)

## Literature and scope of the contribution

The two prior-art records are dated 2 December 2026. Their closing references to future verification describe the stage at which they were written. Both record arXiv, Zenodo, OEIS, local Mathlib, DeepMind `formal-conjectures`, PhysLean/Physlib and Erdős Problems searches. The novelty assessment is limited to the results retrieved. [Ladder search log](lean/SubcubicHuckelNullity/NOVELTY_CHECK.md), [ring search log](lean/DeepDiveExpansionFollowup6/NOVELTY_CHECK.md)

| Target classification | Earlier results and search controls | Scope established here |
| --- | --- | --- |
| `FALSIFICATION_TARGET`, ladders | Rosenblatt and Seymour describe homometric sets. OEIS A401047 already counts unordered pairs at each diameter up to translation and reflection, with the first two pairs at diameter 11. The ladder log records successful arXiv and Zenodo queries, a positive OEIS control, and no relevant entry for the unequal-nullity fingerprint or its shift. Broad molecular-graph searches returned earlier nullity results. | In the end-rung family, the first common distance profile allowing two different adjacency nullities occurs at span 13. Both exhibited ladders have zero deficiency and maximum square packing three. [Rosenblatt and Seymour](https://doi.org/10.1137/0603035), [OEIS A401047](https://oeis.org/A401047) |
| `OPEN_REFINEMENT`, theta rings | Whitney switches preserve circuits. Van der Holst's invariant maximizes nullity over positive semidefinite matrices with prescribed graph pattern and subtracts the number of components. Gutman distinguishes the signed algebraic structure count from the total number of Kekulé structures. Jaume, Molina and Pastine obtain rank twice matching number for bipartite graphs having no cycle of length divisible by four. Each theta cell here contains a square. | For this explicitly labelled family and its fixed unit-weight adjacency matrix, the common cycle space and the fixed unsigned perfect-matching count coexist with an exact nullity and labelled population at every even size. The ring log retrieved the classical controls and no source establishing this conjunction. [Whitney switches](https://arxiv.org/abs/2006.13684), [van der Holst](https://pure.tue.nl/ws/portalfiles/portal/2993359/Metis226444.pdf), [Gutman, Eq. (2)](https://hrcak.srce.hr/file/289582), [Jaume, Molina and Pastine](https://arxiv.org/abs/1810.05802) |

The logs record search limitations. Google Scholar supplied no usable direct results. Some early ladder Zenodo requests timed out. The ring arXiv Atom endpoint returned HTTP 403, and the official advanced-search interface supplied the reported results. Several OEIS JSON requests returned `null`, which the local probe failed to parse. The ring record cross-checked its population queries against the text endpoint. Familiar counts of powers of two, homometric pairs and binomial coefficients are attributed to their ordinary combinatorial sources or derived in the paper.

## Reproduction and axiom closure

A fresh temporary Lake project received byte-identical copies of the ten Lean files, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. Its project build directory started empty. The nine dependency checkouts came from a populated package cache. Each checked-out commit matched the release manifest and each dependency had a clean tracked working tree. Mathlib was at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lean reported `4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) on 64-bit Windows.

```sh
lake exe cache get
lake build
lake env lean lean/SubcubicHuckelNullity/Verify.lean
lake env lean lean/DeepDiveExpansionFollowup6/Verify.lean
```

All four commands exited 0. The cache command found 9,117 dependency files already decompressed. Lake rebuilt both sets of definitions, targets, sanity checks and proofs from the supplied sources and reported a successful build. The ring proof emitted 12 `linter.unusedSimpArgs` warnings. Both verifier invocations completed without warnings and printed the following dependencies (line wrapping normalized).

```text
'subcubichuckelnullity_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.DeepDiveExpansionFollowup6.Verify.0.deepdiveexpansionfollowup6_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The ring verifier's wrapper is module-private. The second printed name is the environment name produced by the path-based command above. The reusable public theorem is `DeepDiveExpansionFollowup6.solution`. The ladder wrapper is public. Both checks trace transitive axiom dependencies.

| Physical source lines | `Defs.lean` | `SanityCheck.lean` | `Target.lean` | `Proof.lean` | `Verify.lean` | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `SubcubicHuckelNullity` | 59 | 83 | 21 | 729 | 9 | 901 |
| `DeepDiveExpansionFollowup6` | 60 | 82 | 26 | 793 | 10 | 971 |
| Both modules | 119 | 165 | 47 | 1,522 | 19 | 1,872 |

A source scan of all ten Lean files found zero `sorry`, `admit` or custom `axiom` declarations, and zero occurrences of `unsafe`, `extern`, `implemented_by`, `native_decide`, `Lean.trustCompiler`, `Lean.ofReduceBool` or `sorryAx`. The finite ladder certificate uses `decide +kernel`. SHA-256 comparisons of the release inputs with the fresh build inputs agreed. The manuscript and metadata were authored outside the Lean source tree.

## Release files

The pre- and post-audit SHA-256 values matched for all ten Lean files, both novelty logs, both exploration scripts, and the three pinned build inputs. Both standalone Python commands in the README also completed with the documented `uv` package pins.

Starting without TeX auxiliaries, two successive `pdflatex -interaction=nonstopmode -halt-on-error main.tex` runs from `paper/` produced seven A4 pages. The final log contained zero errors, warnings, overfull boxes or underfull boxes. Extracted text contained no unresolved references or citations. All seven pages were rendered with Poppler and visually checked, including the rung diagrams, port labels, theorem statements and literal Lean declarations. The eight cited works each have a corresponding bibliography entry and PDF link. SHA-256 of the distributed PDF is `75e4ab6edad3e049b30b7c814dbcef7c517ed0351d1ae8aed161abdbba469b5e`. [Paper](paper/subcubic-huckel-nullity-lean4.pdf), [source](paper/main.tex)

The Zenodo file passed the legacy deposit JSON Schema and the CFF file passed the official CFF 1.2.0 schema. Titles and authors agree with the PDF. The CFF top-level record describes the formalization and its preferred citation identifies the preprint. Repository-relative links in the README and audit resolve to files in this release. [Zenodo metadata](.zenodo.json), [citation metadata](CITATION.cff), [Zenodo schema](https://github.com/zenodo/zenodo/blob/master/zenodo/modules/deposit/jsonschemas/deposits/records/legacyrecord.json), [CFF schema](https://citation-file-format.github.io/1.2.0/schema.json)
