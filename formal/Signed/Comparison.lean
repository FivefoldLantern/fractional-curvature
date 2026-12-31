import Signed.Gram
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Entrywise error bounds, diagonal dominance and the integer trial. -/
namespace FractionalCurvature.Arith
noncomputable section
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {p lo : ℕ} {f s C : Row}

abbrev Vec := Fin N → ℝ
abbrev Mat := Fin N → Fin N → ℝ

theorem error_form (M L : Mat) (a : ℝ)
    (h : ∀ i j, |M i j - L i j| ≤ a) (x : Vec) :
    form M x ≤ form L x + a * (∑ i, |x i|)^2 := by
  unfold form
  rw [sq,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sub_le_iff_le_add',← mul_sub]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_mul,mul_comm a]
  exact mul_le_mul_of_nonneg_left (h i j) (by positivity)

theorem gram_positive (C : Row) (x : Vec) :
    0 ≤ form (gramEntry C) x := by
  have t : form (gramEntry C) x = ∑ k, (∑ i, x i * factor C i k)^2 := by
    unfold form gramEntry
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm (f:=fun k i => ∑ j, x j * factor C j k * (x i * factor C i k))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    ring
  rw [t]
  exact sum_nonneg fun k _ => sq_nonneg _

theorem shifted_form (C : Row) (x : Vec) :
    form (fun i j => gramEntry C i j + offsetDiag i j) x =
      form (gramEntry C) x + delta * ∑ i, x i ^ 2 := by
  unfold form
  simp only [mul_add,sum_add_distrib]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [offsetDiag]
  ring

theorem diagonal_dominates (x : Vec) :
    2*(err:ℝ) * (∑ i, |x i|)^2 ≤ delta * ∑ i, x i ^ 2 := by
  have t := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin N => (1:ℝ)) (fun i => |x i|)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs] at t
  apply le_trans (mul_le_mul_of_nonneg_left t (by positivity))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [N,err,delta]) (by positivity)

theorem comparison_lower (h : validGram f s C lo = true) (b : powers p f = true)
    (hl : lo ≤ U) (x : Vec) : 0 ≤ form (testMatrix p lo) x := by
  have a := error_form (fun i j => gramEntry C i j + offsetDiag i j) (testMatrix p lo)
    (2*(err:ℝ)) (fun i j => by rw [abs_sub_comm]; exact residual h b hl i j) x
  rw [shifted_form] at a
  linarith [gram_positive C x,diagonal_dominates x]

def trialVector (v signs : Row) : Vec :=
  fun i => if signs i = 0 then v i else -(v i : ℝ)

def bits (signs : Row) := check (fun i => decide (signs i ≤ 1)) N

theorem rounded_form {v signs : Row} (bs : bits signs = true) :
    form (fun i j => rounded f lo i j) (trialVector v signs) =
    (trialSum f v signs lo true:ℝ) - trialSum f v signs lo false := by
  unfold form trialSum
  simp only [total_eq,sum_range,Nat.cast_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold bits at bs
  have t (k : Fin N) : signs k = 0 ∨ signs k = 1 := by
    have e : signs k ≤ 1 := of_decide_eq_true (checked bs k.isLt)
    omega
  rcases t i with a|a <;> rcases t j with b|b <;>
    norm_num [trialVector,rounded,trialTerm,a,b] <;> ring

theorem abs_trial (v signs : Row) :
    ∑ i, |trialVector v signs i| = (total v N:ℝ) := by
  rw [total_eq,sum_range,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold trialVector
  split <;> simp

theorem comparison_upper {v signs : Row} (b : powers p f = true)
    (hl : lo ≤ U) (bs : bits signs = true) (h : upperOK f v signs lo = true) :
    form (testMatrix p lo) (trialVector v signs) < 0 := by
  have t := error_form (testMatrix p lo) (fun i j => rounded f lo i j)
    err (approx_test b hl) (trialVector v signs)
  rw [rounded_form bs,abs_trial] at t
  have e : (trialSum f v signs lo true:ℝ) + err * (total v N:ℝ)^2 <
      trialSum f v signs lo false := by
    unfold upperOK at h
    exact_mod_cast of_decide_eq_true h
  linarith

#print axioms comparison_lower
#print axioms comparison_upper
end
end FractionalCurvature.Arith
