import Signed.Polynomial
import Curvature

/-! The stronger circle constant at order one, for comparison. -/
namespace FractionalCurvature.Signed
noncomputable section
open MeasureTheory Real ComplexConjugate
open scoped RealInnerProductSpace
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000


open Finset

theorem length_one (n : Freq 1) : ‖vec n‖ = ((n 0).natAbs : ℝ) := by
  simp [EuclideanSpace.norm_eq,vec,Real.sqrt_sq_eq_abs]

def positiveSide (n : Freq 1) : ℝ := if 0 ≤ n 0 then 1 else 0
def negativeSide (n : Freq 1) : ℝ := if n 0 < 0 then 1 else 0

def common (n m : Freq 1) := min (n 0).natAbs (m 0).natAbs

theorem cauchy_entry (n m : Freq 1) :
    (K 1 n m)^2 - K 1 n m =
      ((common n m : ℝ)^2 - common n m) *
        (positiveSide n * positiveSide m + negativeSide n * negativeSide m) := by
  have a : K 1 n m = if (0 ≤ n 0 ∧ 0 ≤ m 0) ∨ (n 0 < 0 ∧ m 0 < 0) then
      (common n m : ℝ) else 0 := by
    simp only [K,Real.rpow_one,length_one,Pi.sub_apply]
    split
    · have e : (n 0).natAbs + (m 0).natAbs = (n 0 - m 0).natAbs + common n m * 2 := by
        unfold common; omega
      rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0),sub_eq_iff_eq_add',← Nat.cast_add]
      exact_mod_cast e
    · have e : (n 0).natAbs + (m 0).natAbs = (n 0 - m 0).natAbs := by omega
      rw [← Nat.cast_add,e,sub_self,zero_div]
  rw [a]
  unfold positiveSide negativeSide
  split_ifs <;> first | omega | ring

def cut (r : ℕ) (n : Freq 1) (side : Freq 1 → ℝ) : ℝ :=
  if r < (n 0).natAbs then side n else 0

theorem sum_steps (r : ℕ) : ∑ i ∈ range r, 2*(i:ℝ) = (r:ℝ)^2-r := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem cauchy_gram {ι : Type} [Fintype ι] (n : ι → Freq 1) :
    Gram (fun i j => K 1 (n i) (n j)^2-K 1 (n i) (n j)) := by
  let R := ∑ i, (n i 0).natAbs
  let M (r : ℕ) (i j : ι) :=
    2*(r:ℝ)*cut r (n i) positiveSide*cut r (n j) positiveSide +
    2*(r:ℝ)*cut r (n i) negativeSide*cut r (n j) negativeSide
  have t (r : ℕ) : Gram (M r) :=
    (Gram.atom (2*r) (by positivity) (fun i => cut r (n i) positiveSide)).add
      (Gram.atom (2*r) (by positivity) (fun i => cut r (n i) negativeSide))
  convert Gram.many (range R) M t using 1
  funext i j
  have h : common (n i) (n j) ≤ R :=
    (min_le_left _ _).trans (single_le_sum (f:=fun k => (n k 0).natAbs)
      (fun k _ => Nat.zero_le _) (mem_univ i))
  rw [cauchy_entry,← sum_steps,sum_mul,← sum_subset (range_mono h)
    (f:=fun r => M r i j)]
  · refine sum_congr rfl fun k hk => ?_
    obtain ⟨a,b⟩ := lt_min_iff.mp (mem_range.mp hk)
    simp only [M,cut,if_pos a,if_pos b]
    ring
  intro k _ hk
  simp only [mem_range,common,lt_min_iff] at hk
  unfold M cut
  split_ifs <;> first | contradiction | simp_all

open scoped ComplexOrder in
theorem cauchy_circle (S : Finset (Freq 1)) (v : Coeff 1) (x : E 1) :
    Gamma 1 S v v x ≤ Gamma2 1 S v v x := by
  rw [(gamma_forms 1 S v x).1,(gamma_forms 1 S v x).2,
    formC_eq _ _ _ (Ksymm 1) (fun i => (Kzero zero_lt_one i).1),
    formC_eq _ _ _ (fun i j => by rw [Ksymm 1 i j]) (fun i => by simp [(Kzero zero_lt_one i).1])]
  refine ⟨?_,rfl⟩
  let n : ↥(S.erase 0) → Freq 1 := Subtype.val
  let z (i : ↥(S.erase 0)) := phased v x i.val
  have a := (cauchy_gram n).quad univ (fun i => (z i).re)
  have b := (cauchy_gram n).quad univ (fun i => (z i).im)
  change q (fun i j => K 1 (n i) (n j)) z ≤ q (fun i j => K 1 (n i) (n j)^2) z
  simp only [q,coeff,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add,
    add_mul,mul_sub,sum_add_distrib,sum_sub_distrib] at *
  linarith

#print axioms cauchy_circle
end
end FractionalCurvature.Signed
