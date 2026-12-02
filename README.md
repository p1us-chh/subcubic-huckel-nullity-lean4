# Hückel Nullity at Fixed Cycle Data in End-Rung Ladders and Oriented Theta Rings

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24735769.svg)](https://doi.org/10.5281/zenodo.24735769)

**Haohe Chen · Independent Researcher · 2 December 2026**

[Read the preprint (PDF)](paper/subcubic-huckel-nullity-lean4.pdf) · [LaTeX source](paper/main.tex) · [Theorem and reproducibility audit](AUDIT.md)

Which cycle and matching data determine the nullity of an unweighted adjacency matrix? This repository gives two exact answers for finite subcubic graphs. All ranks in the formal statements are over the rationals.

## Results

1. **End-rung ladders.** For two open ladders of the same span with both end rungs present, equal counts of simple cycles of every length force equal nullity at spans 0 through 12. At 13 edges **per rail**, the rung sets `{0,1,3,4,7,8,9,13}` and `{0,1,5,6,7,9,10,13}` give 28-vertex graphs of nullity 0 and 2. Both are connected and Kekulean, with matching deficiency zero and maximum vertex-disjoint square packing three. Cycles with chords count. [Ladder target](lean/SubcubicHuckelNullity/Target.lean)
2. **Oriented theta rings.** For every even `n ≥ 2`, all orientations of a ring of `n` seven-site theta cells give bipartite Hamiltonian graphs of maximum degree three. They share the same binary cycle space on `9n` named bonds and exactly `2^(n+1)` perfect matchings. The nullity counts cyclic agreements in the orientation word. Exactly `2·binom(n,j)` labelled words realize each even nullity `j` from 0 through `n`. All other populations are zero. [Ring target](lean/DeepDiveExpansionFollowup6/Target.lean)

## Reproduce the Lean checks

With elan and Git installed, run these commands from the repository root (the directory containing `lean-toolchain`). The project pins Lean 4.36.0 and Mathlib v4.36.0. On a fresh checkout Lake obtains the dependency revisions recorded in `lake-manifest.json`. [elan installation](https://github.com/leanprover/elan)

```sh
lake exe cache get
lake build
lake env lean lean/SubcubicHuckelNullity/Verify.lean
lake env lean lean/DeepDiveExpansionFollowup6/Verify.lean
```

The default build compiles both modules and their sanity checks. Each verifier reports `[propext, Classical.choice, Quot.sound]`. The public results are `SubcubicHuckelNullity.solution` and `DeepDiveExpansionFollowup6.solution`. The audit includes the complete verifier output and records the ring proof's 12 unused-simplifier-argument warnings. [Audit](AUDIT.md)

## Reproduce the exploratory computations

The Python drivers enumerate rung patterns and orientation words and check graph invariants and rational ranks directly. Both run independently of Lean. The following commands use the package versions from the audit.

```sh
uv run --no-project --python 3.13 --with networkx==3.7 --with sympy==1.14.0 --with z3-solver==5.4.1.0 python lean/SubcubicHuckelNullity/explore.py
uv run --no-project --python 3.13 --with networkx==3.7 --with sympy==1.14.0 python lean/DeepDiveExpansionFollowup6/explore.py
```

The prior-art records preserve the original queries and comparisons. [Ladder searches](lean/SubcubicHuckelNullity/NOVELTY_CHECK.md) · [Ring searches](lean/DeepDiveExpansionFollowup6/NOVELTY_CHECK.md)

## Rebuild the paper

Run twice from `paper/` with a TeX distribution providing pdfLaTeX, TikZ, Latin Modern and the packages listed in `main.tex`. The source reads the two formal target declarations from `../lean/`.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The output is `main.pdf`. The distributed copy is named `subcubic-huckel-nullity-lean4.pdf`.

## Citation and license

The citation metadata identifies the preprint as the preferred citation for this artifact. The paper and the original code are distributed under the MIT license. [Citation metadata](CITATION.cff) · [License](LICENSE)
