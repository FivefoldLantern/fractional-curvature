import Signed.Rounding

/-! Verify a shifted approximate Gram identity, with an entrywise error
small enough for the shift to dominate every row of the residual. -/
namespace FractionalCurvature.Arith
noncomputable section
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
variable {p lo : ℕ} {f s C : Row}

theorem gram_data (h : validGram f s C lo = true) {i : ℕ} (hi : i < N) :
    rpack f C lo i ≤ lpack f s i ∧
    small (lpack f s i - rpack f C lo i) = true ∧
    total (gram C i) N = s i ∧ (∀ k < N, gram C i k ≤ 2*U) ∧ C i < radix^N := by
  unfold validGram at h
  have e := checked h hi
  simp only [validRow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  exact ⟨e.1.1.1.1,e.1.1.1.2,e.1.1.2,
    fun k hk => of_decide_eq_true (checked e.1.2 hk),e.2⟩

theorem row_le (h : validGram f s C lo = true) {i : ℕ} (hi : i < N) :
    s i ≤ N*(2*U) := by
  obtain ⟨_,_,e,b,_⟩ := gram_data h hi
  rw [← e,total_eq]
  exact (sum_le_sum fun k hk => b k (mem_range.mp hk)).trans (by simp)

theorem dot_le (h : validGram f s C lo = true) {i j : ℕ} (hi : i < N) (hj : j < N) :
    dot C i j ≤ N*(2*U*(2*U)) := by
  have a := (gram_data h hi).2.2.2.1
  have b := (gram_data h hj).2.2.2.1
  unfold dot
  exact (sum_le_sum fun k hk => Nat.mul_le_mul
    (a k (mem_range.mp hk)) (b k (mem_range.mp hk))).trans (by simp)

theorem compare_row (h : validGram f s C lo = true) (b : powers p f = true) (hl : lo ≤ U)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    rhs f lo i j + dot C i j ≤ lhs f s i j ∧
    lhs f s i j ≤ rhs f lo i j + dot C i j + 2*err := by
  have left (k : ℕ) (hk : k < N) : lhs f s i k < radix := by
    unfold lhs
    have l := Nat.pow_le_pow_left (r_le b hi hk) 2
    have t := Nat.mul_le_mul_left U (Nat.add_le_add (row_le h hi) (row_le h hk))
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add l t) err) (by decide)
  have right (k : ℕ) (hk : k < N) : rhs f lo i k + dot C i k + 2*err < radix := by
    unfold rhs
    have l := Nat.mul_le_mul hl (r_le b hi hk)
    have t : (if i=k then delta else 0) ≤ delta := by split <;> simp
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_right l (N*U*U)) t) (dot_le h hi hk)) (2*err)) (by decide)
  have e : pack (fun k => rhs f lo i k + dot C i k) N = rpack f C lo i := by
    rw [pack_add,dot_pack C (fun k hk => (gram_data h hk).2.2.2.2)]
    rfl
  obtain ⟨u,v,_⟩ := gram_data h hi
  exact packing_comparison (l:=lhs f s i) (r:=fun k => rhs f lo i k + dot C i k)
    left right (by rw [e]; exact u) (by rw [e]; exact v) hj

def factor (C : Row) (i k : Fin N) : ℝ := (gram C i k:ℝ) - U
def gramEntry (C : Row) (i j : Fin N) : ℝ := ∑ k, factor C i k * factor C j k
def offsetDiag (i j : Fin N) : ℝ := if i = j then delta else 0

theorem gram_entry_sum (h : validGram f s C lo = true) (i j : Fin N) :
    gramEntry C i j = (dot C i j : ℝ) - (U:ℝ) * (s i + (s j:ℝ)) + N*(U:ℝ)*U := by
  have e (i : Fin N) : (∑ k : Fin N, (gram C i k : ℝ)) = s i := by
    rw [← (gram_data h i.isLt).2.2.1,total_eq,Finset.sum_range,Nat.cast_sum]
  have t (k : Fin N) : factor C i k * factor C j k =
      (gram C i k:ℝ) * gram C j k - U * ((gram C i k:ℝ)+gram C j k) + U*(U:ℝ) := by
    unfold factor; ring
  unfold gramEntry dot
  simp only [t,sum_add_distrib,sum_sub_distrib,← mul_sum,e,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_range,Nat.cast_sum,Nat.cast_mul]
  ring

theorem gram_residual (h : validGram f s C lo = true) (b : powers p f = true)
    (hl : lo ≤ U) (i j : Fin N) :
    |rounded f lo i j - (gramEntry C i j + offsetDiag i j)| ≤ err := by
  obtain ⟨u,v⟩ := compare_row h b hl i.isLt j.isLt
  have a : (↑(rhs f lo i j + dot C i j) : ℝ) ≤ ↑(lhs f s i j) := by exact_mod_cast u
  have c : (↑(lhs f s i j) : ℝ) ≤ ↑(rhs f lo i j + dot C i j + 2*err) := by exact_mod_cast v
  have dit : ((if i.val=j.val then delta else 0:ℕ):ℝ) = offsetDiag i j := by
    simp only [Fin.val_inj, offsetDiag]; split <;> simp
  simp only [rhs,lhs,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,dit] at a c
  rw [rounded,gram_entry_sum h,abs_le]
  constructor <;> linarith

theorem residual (h : validGram f s C lo = true) (b : powers p f = true)
    (hl : lo ≤ U) (i j : Fin N) :
    |testMatrix p lo i j - (gramEntry C i j + offsetDiag i j)| ≤ 2*(err:ℝ) := by
  rw [two_mul]
  exact (abs_sub_le _ (rounded f lo i j) _).trans
    (add_le_add (approx_test b hl i j) (gram_residual h b hl i j))

#print axioms compare_row
#print axioms residual
end
end FractionalCurvature.Arith
