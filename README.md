# A uniform curvature bound for the fractional Laplacian on the circle

[Five-page paper](paper/fractional-curvature.pdf) · [LaTeX](paper/fractional-curvature.tex) · [Main proof](formal/Curvature.lean) · [Additional proofs](formal/Signed/) · [Numerical checks](verify.py) · [BibTeX](citation.bib)

For an order γ strictly between 1 and 2, can the curvature on the first N positive Fourier modes tend to zero as N grows? [Fontes, Conjecture 5.7](https://arxiv.org/pdf/2602.19192v2#page=9) asks for a positive limit. Our lower bound is **2 − 2^(γ−1)**, independent of N. The upper bound is the smaller of 1 and 2^γ times this lower bound.

The proof keeps the contribution of the first increment to every partial sum. The limit vanishes at linear order as γ approaches 2 from below. The exact limit for a given γ remains undetermined in this work.

## Verification map

| Statement in the paper | What can be checked |
| --- | --- |
| Lemmas 2.1 and 3.1 | [Intervals](formal/Signed/Intervals.lean) proves the telescoping identity, the lower bound and strict positivity. [Complements](formal/Signed/Complements.lean) treats the triangular matrix and Schur step. [Differences](formal/Signed/Differences.lean) proves the mean value argument. `shape` proves the signs for the actual powers. |
| Theorem 1.1, inequality (2) | `two_sided` proves both bounds for the infimum over nonzero real vectors in every dimension. `positive_definite` proves positivity of the denominator. |
| Conjecture 5.7 | `cutoff_limit` proves that the complex cutoff infima converge to this positive real infimum. Index n uses the first n + 1 positive modes. |
| Theorem 1.1, decay as γ approaches 2 | `linear_decay` gives uniform linear bounds. [Endpoint](formal/Signed/Endpoint.lean) proves monotonicity in the cutoff, the limit of the gap divided by 2 − γ and the two strict bounds at γ = 1.99. |
| Proposition 4.1 | [Integral](formal/Signed/Integral.lean) proves absolute integrability and the integral identity. [Stable](formal/Signed/Stable.lean) gives the cube estimate. [Schur](formal/Signed/Schur.lean) proves both inequalities in `proposition_4_1` for every finite set of nonzero lattice frequencies. |
| Trigonometric polynomials | [Polynomial](formal/Signed/Polynomial.lean) derives the two Fourier multipliers and proves the pointwise inequality. [Torus](formal/Signed/Torus.lean) proves periodicity. [Cauchy](formal/Signed/Cauchy.lean) proves the constant 1 on the circle at order 1. |
| Examples in Sections 3 and 5 | [Examples](formal/Signed/Examples.lean) gives exact lower and upper bounds for all three complex cutoff infima at N = 300. |

### The finite examples

Each interval includes its left endpoint and excludes its right endpoint.

| γ | Lower bound | Upper bound | Lean declaration |
| --- | ---: | ---: | --- |
| 1.5 | 0.899305 | 0.899315 | `cutoff_150` |
| 1.8 | 0.593545 | 0.593555 | `cutoff_180` |
| 1.99 | 0.046015 | 0.046025 | `cutoff_199` |

The `Data` modules store integer witnesses. The `Check` modules use kernel computation to check scaled powers, Gram factors and trial vectors. [Packing](formal/Signed/Packing.lean) proves that the base-2^192 arithmetic gives valid entrywise comparisons. [Comparison](formal/Signed/Comparison.lean) absorbs the rounding errors into a diagonal allowance for the lower bound and a margin on the trial vector for the upper bound. [Enclosure](formal/Signed/Enclosure.lean) transfers both bounds to the complex infimum. These checks are independent of the optional Python calculation.

## Check the proof

Use the included toolchain and lake manifest. The local checks used Lean 4.33.0 and [mathlib at db584cd](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d). A fresh checkout needs access to the pinned dependencies. From the repository root, with Lean's toolchain manager installed, run

```sh
cd formal
lake exe cache get Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.Calculus.MeanValue Mathlib.Analysis.InnerProductSpace.Projection.Reflection Mathlib.Analysis.Matrix.Order Mathlib.Analysis.SpecialFunctions.ImproperIntegrals Mathlib.Analysis.SpecialFunctions.Integrals.Basic Mathlib.Analysis.SpecialFunctions.Pow.Deriv Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Data.Int.Interval Mathlib.LinearAlgebra.Matrix.Block Mathlib.MeasureTheory.Constructions.HaarToSphere Mathlib.MeasureTheory.Integral.Pi Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace Mathlib.MeasureTheory.Measure.Haar.NormedSpace Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake build Curvature Signed
lake env lean Curvature.lean
lake env leanchecker -v Curvature
for f in Signed/*.lean; do
  name=${f##*/}
  lake env leanchecker -v "Signed.${name%.lean}" || exit 1
done
```

The cache step is optional. The original file prints seven axiom reports. The additional proofs also use only the standard axioms `propext`, `Classical.choice` and `Quot.sound` or a subset. Each replay prints the module name and checks its declarations against the imported environment. The three 300-mode computations may take several minutes. The PDF describes the earlier scope of formal verification. These additional proofs were completed after the manuscript.

## Reproduce the numerical checks

Use Python 3.10 with the packages listed in [requirements.txt](requirements.txt). Run from the repository root without optimized mode.

```sh
python -B verify.py
```

The script tests 19 exact rational interval decompositions, 77 generalized eigenvalue problems with positive frequencies, 16 signed kernels and 3 examples at 90 decimal digits of working precision. Expect a final line starting with `PASS`. The large matrices use double precision. The smallest eigenvalues for N = 300 at γ = 1.5 and γ = 1.8 are about 0.89931 and 0.59355.

## Rebuild and cite

Run `pdflatex -no-shell-escape fractional-curvature.tex` twice inside [paper](paper/). The diagram is part of the source. The tested engine was pdfTeX 1.40.29 from TeX Live 2026.

This is an anonymous, AI-generated preprint. Human mathematical review and peer review are pending. Please cite the paper using [citation.bib](citation.bib) and include the revision when referring to code. [CITATION.cff](CITATION.cff) contains the repository metadata.
