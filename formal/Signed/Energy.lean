import Signed.Cube

/-! The polarized increment kernel and its quadratic form. -/
namespace FractionalCurvature.Signed
noncomputable section
open MeasureTheory Real ComplexConjugate
open scoped RealInnerProductSpace
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {d : ℕ}

variable {ι : Type} [Fintype ι]

def coeff (z w : ℂ) := (conj z * w).re
def q (M : ι → ι → ℝ) (v : ι → ℂ) : ℝ := ∑ i, ∑ j, coeff (v i) (v j) * M i j
def inc (n : Freq d) (x : E d) := wave n x - 1
def cosK (n m : Freq d) (x : E d) :=
  1 - Real.cos (phase n x) - Real.cos (phase m x) + Real.cos (phase (n-m) x)

theorem inc_re (n : Freq d) (x : E d) : (inc n x).re = Real.cos (phase n x) - 1 := by
  simp [inc,wave,Complex.exp_re]

theorem inc_im (n : Freq d) (x : E d) : (inc n x).im = Real.sin (phase n x) := by
  simp [inc,wave,Complex.exp_im]

theorem inc_neg (n : Freq d) (x : E d) : inc n (-x) = conj (inc n x) := by
  apply Complex.ext <;> simp [inc_re,inc_im,phase]

theorem cosK_eq (n m : Freq d) (x : E d) :
    cosK n m x = coeff (inc n x) (inc m x) := by
  rw [cosK,phase_sub,Real.cos_sub]
  simp only [coeff,Complex.mul_re,Complex.conj_re,Complex.conj_im,inc_re,inc_im]
  ring

theorem inc_sq (n : Freq d) (x : E d) :
    ‖inc n x‖ ^ 2 = 2*(1-Real.cos (phase n x)) := by
  rw [Complex.sq_norm,Complex.normSq_apply,inc_re,inc_im]
  nlinarith [Real.sin_sq_add_cos_sq (phase n x)]

theorem norm_sq_sum (f : ι → ℂ) : ‖∑ i, f i‖ ^ 2 = ∑ i, ∑ j, coeff (f i) (f j) := by
  have e (z : ℂ) : ‖z‖ ^ 2 = (conj z * z).re := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  rw [e,map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,Complex.re_sum,coeff]

def signal (n : ι → Freq d) (v : ι → ℂ) (x : E d) := ∑ i, v i * inc (n i) x

def energy (n : ι → Freq d) (v : ι → ℂ) (x : E d) :=
  q (fun i j => cosK (n i) (n j) x) v

theorem energy_eq (n : ι → Freq d) (v : ι → ℂ) (x : E d) :
    energy n v x = (‖signal n v x‖ ^ 2 + ‖signal n v (-x)‖ ^ 2)/2 := by
  unfold energy q signal
  rw [norm_sq_sum,norm_sq_sum,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [cosK_eq,inc_neg,inc_neg]
  simp only [coeff,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem energy_nonneg (n : ι → Freq d) (v : ι → ℂ) (x : E d) :
    0 ≤ energy n v x := by rw [energy_eq]; positivity

theorem cosK_integral (n m : Freq d) (hn : n ≠ 0) (hm : m ≠ 0) :
    (∫ x in cube d, cosK n m x) = (2*π)^d * (1 + if n=m then 1 else 0) := by
  have h (a : Freq d) : IntegrableOn (fun x => Real.cos (phase a x)) (cube d) :=
    (show Continuous (fun x => Real.cos (phase a x)) by unfold phase; fun_prop).continuousOn.integrableOn_compact (compact_cube d)
  have b : IntegrableOn (fun _ : E d => (1:ℝ)) (cube d) :=
    continuous_const.continuousOn.integrableOn_compact (compact_cube d)
  have e : (∫ _x in cube d, (1:ℝ)) = (2*π)^d := by
    simpa [phase] using cosine_integral (0 : Freq d)
  unfold cosK
  have c : IntegrableOn (fun x => 1-Real.cos (phase n x)) (cube d) := b.sub (h n)
  have f : IntegrableOn (fun x => 1-Real.cos (phase n x)-Real.cos (phase m x)) (cube d) := c.sub (h m)
  rw [integral_add f (h (n-m)),
    integral_sub c (h m),integral_sub b (h n),e,cosine_integral,cosine_integral,
    cosine_integral,if_neg hn,if_neg hm]
  simp only [sub_eq_zero]
  split <;> ring

theorem continuous_energy (n : ι → Freq d) (v : ι → ℂ) : Continuous (energy n v) := by
  unfold energy q cosK phase; fun_prop

theorem energy_integral (n : ι → Freq d) (inj : Function.Injective n) (nz : ∀ i, n i ≠ 0)
    (v : ι → ℂ) :
    (∫ x in cube d, energy n v x) = (2*π)^d * (∑ i, ‖v i‖^2 + ‖∑ i, v i‖^2) := by
  classical
  have c (i j : ι) : IntegrableOn (fun x => coeff (v i) (v j)*cosK (n i) (n j) x) (cube d) :=
    (show Continuous (fun x => coeff (v i) (v j)*cosK (n i) (n j) x) by
      unfold cosK phase; fun_prop).continuousOn.integrableOn_compact (compact_cube d)
  unfold energy q
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => c i j,norm_sq_sum v,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => c i j)]
  simp_rw [integral_const_mul,cosK_integral _ _ (nz _) (nz _),inj.eq_iff]
  have l : coeff (v i) (v i) = ‖v i‖ ^ 2 := by
    rw [coeff,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  simp only [mul_add,mul_one,Finset.sum_add_distrib,← mul_assoc]
  simp [← Finset.sum_mul,l]
  ring

#print axioms energy_eq
#print axioms energy_integral
end
end FractionalCurvature.Signed
