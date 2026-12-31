# A uniform curvature bound for the fractional Laplacian on the circle

[Five-page paper](paper/fractional-curvature.pdf) · [LaTeX](paper/fractional-curvature.tex) · [Lean proof](formal/Curvature.lean) · [Numerical checks](verify.py) · [BibTeX](citation.bib)

For an order γ strictly between 1 and 2, can the curvature on the first N positive Fourier modes tend to zero as N grows? [Fontes, Conjecture 5.7](https://arxiv.org/pdf/2602.19192v2#page=9) asks for a positive limit. Our lower bound is **2 − 2^(γ−1)**, independent of N. The upper bound is the smaller of 1 and 2^γ times this lower bound.

The proof keeps the contribution of the first increment to every partial sum. The limit vanishes at linear order as γ approaches 2 from below. The exact limit for a given γ remains undetermined in this work.

## Verification map

| Statement in the paper | What can be checked |
| --- | --- |
| Lemmas 2.1 and 3.1 | The text proves the interval identity and the shape of the covariance sequence. Lean groups the intervals by left endpoint in `rest_gram` and `rest_eq`, then proves `shape` for the actual powers. |
| Theorem 1.1, inequality (2) | `two_sided` proves the two inequalities for the infimum over nonzero real vectors in every dimension. `positive_definite` proves positivity of the denominator. |
| Conjecture 5.7 | `cutoff_limit` proves that the complex cutoff infima converge to this positive real infimum. Index n uses the first n + 1 positive modes. |
| Theorem 1.1, decay as γ approaches 2 | The accompanying Lean extension `linear_decay` bounds the limiting curvature between log(2) · (2 − γ) and 8 log(2) · (2 − γ) throughout 1 < γ < 2. |
| Proposition 4.1 on signed modes and the generator interpretation | Analytic proofs in the manuscript. These are outside the formalization. |
| Examples in Sections 3 and 5 | Reproduced by the optional numerical checks below. The proofs do not use numerical estimates. |

## Check the proof

Use the included toolchain and lake manifest. The local checks used Lean 4.33.0 and [mathlib at db584cd](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d). A fresh checkout needs access to the pinned dependencies. From the repository root, with Lean's toolchain manager installed, run

```sh
cd formal
lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Deriv Mathlib.Analysis.Calculus.MeanValue Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.GCongr Mathlib.Tactic.FieldSimp Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Int.Interval
lake build Curvature
lake env lean Curvature.lean
lake env leanchecker -v Curvature
```

The cache step is optional. The last two commands should print seven axiom reports and `replaying Curvature`, respectively. Each report lists only `propext`, `Classical.choice` and `Quot.sound`. The replay checks the declarations in this module against their imported environment. The PDF records the scope at the time of writing, before the formal proof of linear decay was added.

## Reproduce the numerical checks

Use Python 3.10 with the packages listed in [requirements.txt](requirements.txt). Run from the repository root without optimized mode.

```sh
python -B verify.py
```

The script tests 19 exact rational interval decompositions, 77 generalized eigenvalue problems with positive frequencies, 16 signed kernels and 3 examples at 90 decimal digits of working precision. Expect a final line starting with `PASS`. The large matrices use double precision. The smallest eigenvalues for N = 300 at γ = 1.5 and γ = 1.8 are about 0.89931 and 0.59355.

## Rebuild and cite

Run `pdflatex -no-shell-escape fractional-curvature.tex` twice inside [paper](paper/). The diagram is part of the source. The tested engine was pdfTeX 1.40.29 from TeX Live 2026.

This is an anonymous, AI-generated preprint. Human mathematical review and peer review are pending. Please cite the paper using [citation.bib](citation.bib) and include the revision when referring to code. [CITATION.cff](CITATION.cff) contains the repository metadata.
