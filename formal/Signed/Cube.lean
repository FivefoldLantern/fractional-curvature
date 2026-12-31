import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Orthogonality of the integer frequencies on the Euclidean cube. -/
namespace FractionalCurvature.Signed
noncomputable section
open MeasureTheory Real ComplexConjugate
open scoped RealInnerProductSpace
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {d : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Freq (d : ℕ) := Fin d → ℤ
def vec (n : Freq d) : E d := WithLp.toLp 2 fun i => (n i : ℝ)
def phase (n : Freq d) (x : E d) := ⟪vec n,x⟫
def wave (n : Freq d) (x : E d) := Complex.exp ((phase n x:ℂ)*Complex.I)
def cube (d : ℕ) : Set (E d) := {x | ∀ i, x i ∈ Set.Icc (-π) π}

@[simp] theorem vec_zero : vec (0 : Freq d) = 0 := by ext i; simp [vec]

theorem vec_sub (n m : Freq d) : vec (n-m) = vec n - vec m := by
  ext i; simp [vec]

theorem phase_sub (n m : Freq d) (x : E d) : phase (n-m) x = phase n x - phase m x := by
  rw [phase,vec_sub,inner_sub_left]; rfl

theorem compact_cube (d : ℕ) : IsCompact (cube d) := by
  have e : cube d = (WithLp.toLp 2 : (Fin d → ℝ) → E d) ''
      (Set.univ.pi fun _ => Set.Icc (-π) π) := by
    ext x
    constructor
    · intro h
      exact ⟨x.ofLp,fun i _ => h i,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact fun i => hy i (Set.mem_univ _)
  rw [e]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)

theorem cube_norm {x : E d} (hx : x ∈ cube d) : ‖x‖ ≤ π * √(d:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  refine le_trans (Finset.sum_le_sum (g:=fun _ => π^2) (fun i _ => ?_)) ?_
  · exact pow_le_pow_left₀ (norm_nonneg _) (abs_le.mpr (hx i)) 2
  simp [mul_comm]

theorem wave_interval (k : ℤ) :
    (∫ t in Set.Icc (-π) π, Complex.exp ((k:ℂ) * Complex.I * t)) =
      if k = 0 then (2:ℂ)*π else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  by_cases h : k = 0
  · subst k
    simp
    ring
  rw [if_neg h,integral_exp_mul_complex (by simp [h] : (k:ℂ)*Complex.I ≠ 0)]
  have e : Complex.exp ((k:ℂ)*Complex.I*π) = Complex.exp ((k:ℂ)*Complex.I*(-π)) := by
    conv_lhs => rw [show (k:ℂ)*Complex.I*π = (k:ℂ)*(2*π*Complex.I)+(k:ℂ)*Complex.I*(-π) by ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]
  rw [Complex.ofReal_neg,e,sub_self,zero_div]

theorem wave_integral (n : Freq d) :
    (∫ x in cube d, wave n x) = if n=0 then (((2*π:ℝ)^d:ℝ):ℂ) else 0 := by
  let s := Set.univ.pi fun _ : Fin d => Set.Icc (-π) π
  let g (i : Fin d) (r : ℝ) := Complex.exp ((n i : ℂ)*Complex.I*r)
  have e (x : Fin d → ℝ) : wave n (WithLp.toLp 2 x) = ∏ i, g i (x i) := by
    unfold wave phase g
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Complex.ofReal_sum,Finset.sum_mul,
      Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [vec]
    congr 1
    ring
  have h : (∫ x in cube d, wave n x) = ∫ x in s, ∏ i, g i (x i) := by
    have hs : MeasurableSet s := by
      unfold s
      exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
    rw [← integral_indicator (compact_cube d).measurableSet,
      ← integral_indicator hs,
      ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm.integral_comp']
    apply integral_congr_ae
    filter_upwards with x
    change (cube d).indicator (wave n) (WithLp.toLp 2 x) = _
    have a : WithLp.toLp 2 x ∈ cube d ↔ x ∈ s := by
      constructor
      · exact fun h i _ => h i
      exact fun h i => h i (Set.mem_univ _)
    by_cases h : x ∈ s
    · rw [Set.indicator_of_mem (a.mpr h),Set.indicator_of_mem h,e]
    rw [Set.indicator_of_notMem (mt a.mp h),Set.indicator_of_notMem h]
  rw [h]
  change (∫ x, ∏ i, g i (x i) ∂(Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict s) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  simp only [g,wave_interval]
  by_cases q : n = 0
  · simp [q]
  rw [if_neg q]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp q
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem cosine_integral (n : Freq d) :
    (∫ x in cube d, Real.cos (phase n x)) = if n=0 then (2*π)^d else 0 := by
  have h : IntegrableOn (wave n) (cube d) :=
    (show Continuous (wave n) by unfold wave phase; fun_prop).continuousOn.integrableOn_compact (compact_cube d)
  have t := integral_re h
  have a (x : E d) : RCLike.re (wave n x) = Real.cos (phase n x) := by
    change (wave n x).re = _
    simp [wave,Complex.exp_re]
  simp_rw [a] at t
  rw [t,wave_integral]
  split
  · exact Complex.ofReal_re _
  · simp

#print axioms cube_norm
#print axioms wave_integral
#print axioms cosine_integral
end
end FractionalCurvature.Signed
