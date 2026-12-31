import Signed.Energy
import Signed.Radial
import Mathlib.Analysis.Matrix.Order

/-! Signed-frequency inequalities from the normalized jump integral. -/
namespace FractionalCurvature.Signed
noncomputable section
open MeasureTheory Real ComplexConjugate
open scoped RealInnerProductSpace
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {d : ℕ}

open scoped Matrix
variable {ι : Type} [Fintype ι]

def K (p : ℝ) (n m : Freq d) :=
  (‖vec n‖^p + ‖vec m‖^p - ‖vec (n-m)‖^p)/2

def radius (d : ℕ) (p : ℝ) := (π * √(d:ℝ))^((d:ℝ)+p)
def bound (d : ℕ) (hd : 0 < d) (p : ℝ) := (2*π)^d/(2*A d hd p * radius d p)

theorem radius_pos (hd : 0 < d) (p : ℝ) : 0 < radius d p := by unfold radius; positivity

theorem weighted_pair (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2)
    (n m : Freq d) :
    Integrable (fun x => cosK n m x / ‖x‖^((d:ℝ)+p)) ∧
    (∫ x, cosK n m x / ‖x‖^((d:ℝ)+p)) = 2*A d hd p * K p n m := by
  have e : (fun x => cosK n m x / ‖x‖^((d:ℝ)+p)) =
      (fun x => jump p (vec n) x + jump p (vec m) x - jump p (vec (n-m)) x) := by
    funext x
    unfold cosK jump phase
    ring
  rw [e]
  have h := jump_integrable hd hp hu
  refine ⟨((h _).add (h _)).sub (h _),?_⟩
  have f : Integrable (fun x => jump p (vec n) x + jump p (vec m) x) := (h _).add (h _)
  rw [integral_sub f (h _),integral_add (h _) (h _)]
  simp_rw [normalized_jump hd hp,K]
  ring

theorem weighted_energy (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2)
    (n : ι → Freq d) (v : ι → ℂ) :
    Integrable (fun x => energy n v x / ‖x‖^((d:ℝ)+p)) ∧
    (∫ x, energy n v x / ‖x‖^((d:ℝ)+p)) =
      2*A d hd p * q (fun i j => K p (n i) (n j)) v := by
  have g (i j : ι) := ((weighted_pair hd hp hu (n i) (n j)).1).const_mul (coeff (v i) (v j))
  have h (i : ι) := integrable_finsetSum Finset.univ (fun j _ => g i j)
  simp only [energy,q,Finset.sum_div,mul_div_assoc]
  refine ⟨integrable_finsetSum _ (fun i _ => h i),?_⟩
  rw [integral_finsetSum _ (fun i _ => h i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => g i j),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,(weighted_pair hd hp hu _ _).2]
  ring

theorem cube_comparison (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2)
    (n : ι → Freq d) (inj : Function.Injective n) (nz : ∀ i, n i ≠ 0) (v : ι → ℂ) :
    (2*π)^d * (∑ i, ‖v i‖^2 + ‖∑ i, v i‖^2) / radius d p ≤
      2*A d hd p * q (fun i j => K p (n i) (n j)) v := by
  obtain ⟨g,e⟩ := weighted_energy hd hp hu n v
  rw [← e,← energy_integral n inj nz v,← integral_div]
  apply le_trans _ (setIntegral_le_integral g (Filter.Eventually.of_forall (fun x =>
    div_nonneg (energy_nonneg n v x) (by positivity))) (s:=cube d))
  apply setIntegral_mono_on ((continuous_energy n v).continuousOn.integrableOn_compact
    (compact_cube d) |>.div_const _) g.integrableOn (compact_cube d).measurableSet
  intro x hx
  by_cases hx' : x = 0
  · subst x
    simp [energy_eq,signal,inc,wave,phase]
  apply div_le_div_of_nonneg_left (energy_nonneg _ _ _) (by positivity)
  exact Real.rpow_le_rpow (norm_nonneg _) (cube_norm hx) (by positivity)

theorem A_pos (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2) : 0 < A d hd p := by
  let n : Freq d := fun _ => 1
  have nz : n ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0,hd⟩)
  have e := cube_comparison hd hp hu (fun _ : Unit => n) (fun i j _ => Subsingleton.elim _ _)
    (fun _ => nz) (fun _ => 1)
  have a : 0 ≤ A d hd p := integral_nonneg (jump_nonneg _ _)
  by_contra! z
  rw [le_antisymm z a] at e
  simp at e
  have u := radius_pos hd p
  exact (not_lt.mpr e) (by positivity)

theorem bound_pos (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2) : 0 < bound d hd p :=
  div_pos (by positivity) (mul_pos (mul_pos two_pos (A_pos hd hp hu)) (radius_pos hd p))

theorem signed_lower (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2)
    (n : ι → Freq d) (inj : Function.Injective n) (nz : ∀ i, n i ≠ 0) (v : ι → ℂ) :
    bound d hd p * (∑ i, ‖v i‖^2 + ‖∑ i, v i‖^2) ≤ q (fun i j => K p (n i) (n j)) v := by
  have h := (div_le_iff₀ (radius_pos hd p)).mp (cube_comparison hd hp hu n inj nz v)
  rw [bound,div_mul_eq_mul_div,div_le_iff₀
    (mul_pos (mul_pos two_pos (A_pos hd hp hu)) (radius_pos hd p))]
  exact h.trans_eq (by ring)

#print axioms signed_lower
end
end FractionalCurvature.Signed
