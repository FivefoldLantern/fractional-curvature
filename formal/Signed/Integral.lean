import Signed.Stable

/-! Absolute integrability and the complex Fourier energy identity. -/
namespace FractionalCurvature.Signed
noncomputable section
open MeasureTheory Real ComplexConjugate
open scoped RealInnerProductSpace
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {d : ℕ}

variable {ι : Type} [Fintype ι]

theorem pair_integrable (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2)
    (n m : Freq d) :
    Integrable (fun x => conj (inc n x) * inc m x / (‖x‖^((d:ℝ)+p) : ℝ)) := by
  apply ((jump_integrable hd hp hu (vec n)).add (jump_integrable hd hp hu (vec m))).mono'
  · unfold inc wave phase
    apply Measurable.aestronglyMeasurable; fun_prop
  filter_upwards with x
  simp only [Complex.norm_div,Complex.norm_mul,Complex.norm_conj,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖x‖^((d:ℝ)+p)),Pi.add_apply,jump,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change _ ≤ 1 - Real.cos (phase n x) + (1 - Real.cos (phase m x))
  nlinarith [inc_sq n x, inc_sq m x, sq_nonneg (‖inc n x‖ - ‖inc m x‖)]

def density (p : ℝ) (n : ι → Freq d) (v : ι → ℂ) (x : E d) :=
  ‖signal n v x‖^2 / ‖x‖^((d:ℝ)+p)

theorem density_integrable (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2)
    (n : ι → Freq d) (v : ι → ℂ) :
    Integrable (density p n v) ∧ Integrable (fun x => density p n v (-x)) := by
  have h := (weighted_energy hd hp hu n v).1.const_mul (2:ℝ)
  constructor <;> apply h.mono' <;>
    first | (unfold density signal inc wave phase; apply Measurable.aestronglyMeasurable; fun_prop)
          | (filter_upwards with x; simp only [density,norm_neg,Real.norm_eq_abs,abs_of_nonneg
             (by positivity : 0 ≤ ‖signal n v x‖^2 / ‖x‖^((d:ℝ)+p)),abs_of_nonneg
             (by positivity : 0 ≤ ‖signal n v (-x)‖^2 / ‖x‖^((d:ℝ)+p)),energy_eq,← mul_div_assoc]
             apply div_le_div_of_nonneg_right _ (by positivity)
             nlinarith [sq_nonneg ‖signal n v x‖,sq_nonneg ‖signal n v (-x)‖])

theorem integral_formula (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2)
    (n : ι → Freq d) (v : ι → ℂ) :
    q (fun i j => K p (n i) (n j)) v =
      (1 / (2*A d hd p)) * ∫ x, ‖signal n v x‖^2 / ‖x‖^((d:ℝ)+p) := by
  have e (x : E d) : energy n v x / ‖x‖^((d:ℝ)+p) =
      (density p n v x + density p n v (-x))/2 := by
    rw [energy_eq,density,density,norm_neg]; ring
  have t := (weighted_energy hd hp hu n v).2
  obtain ⟨a,b⟩ := density_integrable hd hp hu n v
  have inv : (∫ x, density p n v (-x)) = ∫ x, density p n v x := by
    simpa using (Measure.integral_comp_smul (volume : Measure (E d)) (density p n v) (-1))
  simp_rw [e] at t
  rw [integral_div,integral_add a b,inv,add_self_div_two] at t
  change _ = _ * ∫ x, density p n v x
  rw [t,← mul_assoc,one_div,inv_mul_cancel₀ (mul_pos two_pos (A_pos hd hp hu)).ne',one_mul]

#print axioms pair_integrable
#print axioms integral_formula
end
end FractionalCurvature.Signed
