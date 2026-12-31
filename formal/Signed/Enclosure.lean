import Signed.Comparison

/-! Bounds on the actual finite-dimensional complex infimum. -/
namespace FractionalCurvature.Arith
noncomputable section
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {p lo : ℕ} {f s C : Row}

theorem scaling (a p : ℕ) (x : Vec) :
    form (testMatrix p a) x = scale^2 *
      (form (fun i j => modes (order p) N i j ^ 2) x -
       level a * form (modes (order p) N) x) := by
  have t := scale_pos.ne'
  unfold form
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold testMatrix level
  dsimp only
  field_simp

theorem upper_witness {v signs : Row} (b : powers p f = true)
    (hl : lo ≤ U) (bs : bits signs = true) (h : upperOK f v signs lo = true)
    (hp : 1 < order p) (hu : order p < 2) :
    ∃ x ∈ values (order p) N, x < level lo := by
  let x := trialVector v signs
  have t : form (testMatrix p lo) x < 0 := comparison_upper b hl bs h
  have hx : x ≠ 0 := by
    intro e
    rw [e] at t
    simp [form] at t
  refine ⟨_,embed hx,?_⟩
  rw [div_lt_iff₀ (positive_definite hp hu _ _ hx)]
  rw [scaling] at t
  exact sub_neg.mp (neg_of_mul_neg_right t (sq_nonneg _))

theorem lower_witness (h : validGram f s C lo = true) (b : powers p f = true)
    (hl : lo ≤ U) (hp : 1 < order p) (hu : order p < 2) :
    level lo ∈ lowerBounds (values (order p) N) := by
  have r (x : Vec) :
      level lo * form (modes (order p) N) x ≤ form (fun i j => modes (order p) N i j^2) x := by
    have a := comparison_lower h b hl x
    rw [scaling] at a
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right a (sq_pos_of_pos scale_pos))
  rintro _ ⟨v,hv,rfl⟩
  rw [le_div_iff₀ (herm_pos hp hu _ _ hv),herm_split,herm_split,mul_add]
  exact add_le_add (r _) (r _)

theorem enclosed {hi : ℕ} {v signs : Row} (hp : 1 < order p) (hu : order p < 2)
    (hl : lo ≤ U) (hh : hi ≤ U) (b : powers p f = true) (bs : bits signs = true)
    (a : upperOK f v signs hi = true) (l : validGram f s C lo = true) :
    level lo ≤ finiteCurvature (order p) 299 ∧ finiteCurvature (order p) 299 < level hi := by
  obtain ⟨x,hx,e⟩ := upper_witness b hh bs a hp hu
  have m := lower_witness l b hl hp hu
  exact ⟨le_csInf ⟨x,hx⟩ m,lt_of_le_of_lt (csInf_le ⟨_,m⟩ hx) e⟩

#print axioms enclosed
end
end FractionalCurvature.Arith
