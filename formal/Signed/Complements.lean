import Signed.Intervals
import Signed.Schur
import Mathlib.LinearAlgebra.Matrix.Block

/-! Matrix conventions and auxiliary claims used in Sections 1 and 2. -/
namespace FractionalCurvature
noncomputable section
open Signed ComplexConjugate
set_option maxHeartbeats 1800000

theorem real_hermitian {N : ℕ} (M : Fin N → Fin N → ℝ)
    (s : ∀ i j, M i j = M j i) (z : Fin N → ℂ) :
    (∑ i, ∑ j, conj (z i) * z j * (M i j : ℂ)) = (herm M z : ℂ) := by
  let a := ∑ i, ∑ j, conj (z i) * z j * (M i j : ℂ)
  have e : conj a = a := by
    unfold a
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
    rw [s j i]; ring
  change a = (a.re : ℂ)
  apply Complex.ext
  · rfl
  have t := congrArg Complex.im e
  rw [Complex.conj_im] at t
  rw [Complex.ofReal_im]
  linarith

theorem schur_general {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (s : ∀ i j, M i j = M j i)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ v : ι → ℂ, c * ‖∑ i, v i‖^2 ≤ q M v) :
    (Matrix.of fun i j => M i j ^ 2 - c * M i j).PosSemidef := by
  have g := psd_q s (fun v => le_trans (by positivity) (h v))
  have t : (Matrix.of (fun i j => M i j - c)).PosSemidef := by
    apply psd_q (fun i j => by rw [s i j])
    intro u
    have e : q (fun i j => M i j - c) u = q M u - q (fun _ _ => c) u := by
      simp only [q,mul_sub,Finset.sum_sub_distrib]
    rw [e,q_const,sub_nonneg]
    exact h u
  have e : (fun i j => M i j ^ 2 - c * M i j) = (fun i j => M i j * (M i j - c)) := by
    funext i j
    ring
  rw [e]
  exact g.hadamard t

def triangle (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => if j ≤ i then 1 else 0

theorem triangle_det (N : ℕ) : (triangle N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [triangle]
  intro i j h
  exact if_neg (not_le.mpr h)

theorem singleton_strict (r : ℕ → ℝ) (h : ∀ i, 0 < r i)
    (g : ∀ i, r (i+1) < r i) (d : ∀ i, dropR r (i+1) < dropR r i)
    (N k : ℕ) : 0 < weight r N k k := by
  rw [weight_formula r le_rfl,Nat.sub_self]
  have q := d 0
  unfold dropR at q
  split_ifs <;> linarith [h 0,g 0]

theorem first_column {N : ℕ} (i : Fin (N+1)) : triangle (N+1) i 0 = 1 := by
  simp [triangle]

theorem figure_one :
    (triangle 5).mulVec ![1,0,0,0,0] = ![1,1,1,1,1] ∧
    (triangle 5).mulVec ![0,1,1,1,0] = ![0,1,2,3,3] := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [triangle,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;>
    simp (config := {decide := true}) <;> norm_num

#print axioms first_column
#print axioms figure_one
#print axioms real_hermitian
#print axioms schur_general
#print axioms triangle_det
#print axioms singleton_strict
end
end FractionalCurvature
