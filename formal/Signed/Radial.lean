import Signed.Cube
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The stable jump integral with Lebesgue measure and Euclidean length. -/
namespace FractionalCurvature.Signed
noncomputable section
open MeasureTheory Real ComplexConjugate
open scoped RealInnerProductSpace
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {d : ℕ}

open Set

def jump (p : ℝ) (v x : E d) := (1 - Real.cos ⟪v,x⟫) / ‖x‖^((d:ℝ)+p)

def majorant (d : ℕ) (p c r : ℝ) :=
  (if r < 1 then c^2 * r^2 else 2) / r^((d:ℝ)+p)

theorem majorant_integrable (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2) (c : ℝ) :
    Integrable (fun x : E d => majorant d p c ‖x‖) := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [integrable_fun_norm_addHaar (volume : Measure (E d)) (f:=majorant d p c),finrank_euclideanSpace, Fintype.card_fin]
  have a : IntegrableOn (fun t : ℝ => c^2 * t^(1-p)) (Ioo (0:ℝ) 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith : -1 < 1-p)).const_mul _
  have b : IntegrableOn (fun t : ℝ => 2 * t^(-1-p)) (Ici (1:ℝ)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -1-p < -1) zero_lt_one).const_mul _)
  have eq : Ioi (0:ℝ) = Ioo 0 1 ∪ Ici 1 := by ext; simp
  rw [eq]
  apply IntegrableOn.union
  · refine a.congr_fun ?_ measurableSet_Ioo
    intro t ht
    dsimp only
    rw [smul_eq_mul,majorant,if_pos ht.2]
    have e : t^(d-1) * t^2 / t^((d:ℝ)+p) = t^(1-p) := by
      rw [← pow_add,← Real.rpow_natCast,← Real.rpow_sub ht.1]
      congr 1
      rw [show d-1+2=d+1 by omega,Nat.cast_add,Nat.cast_one]
      ring
    rw [← e]
    ring
  · refine b.congr_fun ?_ measurableSet_Ici
    intro t ht
    have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
    dsimp only
    rw [smul_eq_mul,majorant,if_neg (not_lt.mpr ht)]
    have e : t^(d-1) / t^((d:ℝ)+p) = t^(-1-p) := by
      rw [← Real.rpow_natCast,← Real.rpow_sub ht']
      congr 1
      rw [Nat.cast_sub hd,Nat.cast_one]
      ring
    rw [← e]
    ring

theorem jump_nonneg (p : ℝ) (v x : E d) : 0 ≤ jump p v x :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.rpow_nonneg (norm_nonneg _) _)

theorem jump_integrable (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2) (v : E d) :
    Integrable (jump p v) := by
  apply (majorant_integrable hd hp hu ‖v‖).mono'
  · unfold jump
    exact (by fun_prop : Measurable (fun x : E d => (1-Real.cos ⟪v,x⟫) / ‖x‖^((d:ℝ)+p))).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (jump_nonneg _ _ _)]
  unfold jump majorant
  apply div_le_div_of_nonneg_right _ (by positivity)
  split
  · have e := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) 2
    rw [sq_abs,mul_pow] at e
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=⟪v,x⟫)]
  · linarith [Real.neg_one_le_cos ⟪v,x⟫]

theorem rotate_jump (p : ℝ) {v w : E d} (h : ‖v‖ = ‖w‖) :
    (∫ x, jump p v x) = ∫ x, jump p w x := by
  let U := (ℝ ∙ (v-w))ᗮ.reflection
  have e : U v = w := Submodule.reflection_sub h
  rw [← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding (jump p w)]
  apply integral_congr_ae
  filter_upwards with x
  unfold jump
  rw [← e,U.inner_map_map,U.norm_map]

theorem dilate_jump (p : ℝ) (v : E d) {r : ℝ} (hr : 0 < r) :
    (∫ x, jump p (r • v) x) = r^p * ∫ x, jump p v x := by
  have e (x : E d) : jump p (r • v) x = r^((d:ℝ)+p) * jump p v (r • x) := by
    unfold jump
    rw [real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      Real.mul_rpow hr.le (norm_nonneg _),← div_div]
    rw [← mul_div_assoc,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']
  simp_rw [e]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg _ _ r (hR:=hr.le),
    finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,Real.rpow_add hr,Real.rpow_natCast]
  field_simp

def axis (d : ℕ) (hd : 0 < d) := EuclideanSpace.single (⟨0,hd⟩ : Fin d) (1:ℝ)
def A (d : ℕ) (hd : 0 < d) (p : ℝ) := ∫ x, jump p (axis d hd) x

theorem axis_formula (hd : 0 < d) (p : ℝ) :
    A d hd p = ∫ x : E d, (1-Real.cos (x ⟨0,hd⟩)) / ‖x‖^((d:ℝ)+p) := by
  simp [A,jump,axis,EuclideanSpace.inner_single_left]

theorem normalized_jump (hd : 0 < d) {p : ℝ} (hp : 0 < p) (v : E d) :
    (∫ x, jump p v x) = A d hd p * ‖v‖^p := by
  by_cases h : v = 0
  · simp [h,jump,Real.zero_rpow hp.ne']
  have eq : ‖v‖ = ‖‖v‖ • axis d hd‖ := by simp [axis,norm_smul]
  rw [rotate_jump p eq,dilate_jump _ _ (norm_pos_iff.mpr h),mul_comm]
  rfl

#print axioms jump_integrable
#print axioms normalized_jump
end
end FractionalCurvature.Signed
