import Signed.Stable

/-! The Schur product step in Proposition 4.1. -/
namespace FractionalCurvature.Signed
noncomputable section
open MeasureTheory Real ComplexConjugate
open scoped RealInnerProductSpace
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {d : ℕ}

open scoped Matrix
variable {ι : Type} [Fintype ι]

theorem q_real (M : ι → ι → ℝ) (u : ι → ℝ) :
    q M (fun i => (u i : ℂ)) = star u ⬝ᵥ (Matrix.of M *ᵥ u) := by
  simp only [q,coeff,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,
    dotProduct,Matrix.mulVec,Matrix.of_apply,Finset.mul_sum,Pi.star_apply,star_trivial]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem q_nonneg {M : ι → ι → ℝ} (h : (Matrix.of M).PosSemidef) (v : ι → ℂ) :
    0 ≤ q M v := by
  have e : q M v = q M (fun i => ((v i).re:ℂ)) + q M (fun i => ((v i).im:ℂ)) := by
    unfold q
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [coeff]; ring
  rw [e,q_real,q_real]
  exact add_nonneg (h.dotProduct_mulVec_nonneg _) (h.dotProduct_mulVec_nonneg _)

theorem Ksymm (p : ℝ) (m n : Freq d) : K p m n = K p n m := by
  rw [K,K,vec_sub,vec_sub,norm_sub_rev,add_comm]

theorem Kzero {p : ℝ} (hp : 0 < p) (n : Freq d) : K p 0 n = 0 ∧ K p n 0 = 0 := by
  have t : vec (-n) = -vec n := by ext i; simp [vec]
  simp [K,t,Real.zero_rpow hp.ne']

theorem q_const (a : ℝ) (v : ι → ℂ) : q (fun _ _ => a) v = a * ‖∑ i, v i‖^2 := by
  rw [norm_sq_sum,q,mul_comm,Finset.sum_mul]
  simp only [Finset.sum_mul]

theorem psd_q {M : ι → ι → ℝ} (s : ∀ i j, M i j = M j i) (h : ∀ v, 0 ≤ q M v) :
    (Matrix.of M).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa only [Matrix.of_apply,star_trivial] using s j i
  intro u
  rw [← q_real]
  exact h _

theorem signed_square (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2)
    (n : ι → Freq d) (inj : Function.Injective n) (nz : ∀ i, n i ≠ 0) (v : ι → ℂ) :
    bound d hd p * q (fun i j => K p (n i) (n j)) v ≤
      q (fun i j => K p (n i) (n j)^2) v := by
  let M (i j : ι) := K p (n i) (n j)
  let a := bound d hd p
  have b := signed_lower hd hp hu n inj nz
  have ha : 0 < a := bound_pos hd hp hu
  have g : (Matrix.of M).PosSemidef :=
    psd_q (fun _ _ => Ksymm _ _ _) (fun v => le_trans (by unfold a at ha; positivity) (b v))
  have t : (Matrix.of (fun i j => M i j - a)).PosSemidef := by
    apply psd_q (fun i j => by rw [show M i j = M j i from Ksymm p _ _])
    intro u
    have e : q (fun i j => M i j - a) u = q M u - q (fun _ _ => a) u := by
      simp only [q,mul_sub,Finset.sum_sub_distrib]
    rw [e,q_const,sub_nonneg]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (Finset.sum_nonneg (fun i _ => sq_nonneg _))) ha.le) (b u)
  have z := q_nonneg (M:=fun i j => M i j * (M i j-a)) (g.hadamard t) v
  apply sub_nonneg.mp
  refine z.trans_eq ?_
  unfold q
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [M,a]
  ring

theorem proposition_4_1 (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2)
    (S : Finset (Freq d)) (hs : (0 : Freq d) ∉ S) :
    0 < A d hd p ∧ 0 < bound d hd p ∧ ∀ v : S → ℂ,
    bound d hd p * (∑ i, ‖v i‖^2 + ‖∑ i, v i‖^2) ≤ q (fun i j => K p i.val j.val) v ∧
    bound d hd p * q (fun i j => K p i.val j.val) v ≤ q (fun i j => K p i.val j.val ^ 2) v := by
  have nz : ∀ i : S, i.val ≠ 0 := fun i h => hs (h ▸ i.property)
  exact ⟨A_pos hd hp hu,bound_pos hd hp hu,fun v =>
    ⟨signed_lower hd hp hu _ Subtype.val_injective nz v,
     signed_square hd hp hu _ Subtype.val_injective nz v⟩⟩

#print axioms signed_square
#print axioms proposition_4_1
end
end FractionalCurvature.Signed
