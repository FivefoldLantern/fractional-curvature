import Curvature

/-! Interval weights and the general covariance lemma, with zero-based indices. -/
namespace FractionalCurvature
noncomputable section
open Finset
set_option maxHeartbeats 3000000

def edgeWeight (r : ℕ → ℝ) (N i b : ℕ) :=
  r (b-i) - if b < N then r (b+1-i) else 0

def weight (r : ℕ → ℝ) (N a b : ℕ) :=
  edgeWeight r N a b - if a = 0 then 0 else edgeWeight r N (a-1) b

theorem weight_formula (r : ℕ → ℝ) {N a b : ℕ} (hab : a ≤ b) :
    let s : ℝ := if a = 0 then 0 else 1
    let t : ℝ := if b < N then 1 else 0
    weight r N a b = r (b-a) - (s+t)*r (b-a+1) + s*t*r (b-a+2) := by
  unfold weight edgeWeight
  rw [show b+1-a=b-a+1 by omega]
  by_cases ha : a = 0
  · subst a
    split_ifs <;> first | contradiction | ring
  rw [show b-(a-1)=b-a+1 by omega,show b+1-(a-1)=b-a+2 by omega]
  split_ifs <;> first | contradiction | ring

theorem weight_nonneg (r : ℕ → ℝ) (h : ∀ i, 0 ≤ r i)
    (g : ∀ i, r (i+1) ≤ r i) (d : ∀ i, dropR r (i+1) ≤ dropR r i)
    {N a b : ℕ} (hab : a ≤ b) : 0 ≤ weight r N a b := by
  rw [weight_formula r hab]
  have q := d (b-a)
  unfold dropR at q
  split_ifs <;> linarith [h (b-a),g (b-a)]

theorem interval_sum (r : ℕ → ℝ) {i j N : ℕ} (h : i ≤ j) (u : j ≤ N) :
    ∑ a ∈ range (i+1), ∑ b ∈ Icc j N, weight r N a b = r (j-i) := by
  have e (b k : ℕ) : ∑ a ∈ range (k+1), weight r N a b = edgeWeight r N k b := by
    induction k with
    | zero => simp [weight]
    | succ k ih => rw [sum_range_succ,ih]; simp [weight]
  rw [sum_comm]
  simp only [e]
  induction u using Nat.decreasingInduction with
  | self => simp [edgeWeight]
  | of_succ j hj ih =>
    have a : Icc j N = insert j (Icc (j+1) N) := by ext; simp; omega
    rw [a,sum_insert (by simp),ih (by omega),edgeWeight,if_pos hj]
    ring

theorem singleton_weight (r : ℕ → ℝ) (N : ℕ) :
    weight r N 0 0 = if N = 0 then r 0 else dropR r 0 := by
  cases N <;> simp [weight,edgeWeight,dropR]

def cumulative (r : ℕ → ℝ) (m n : ℕ) :=
  ∑ i ∈ range m, ∑ j ∈ range n, r (offset i j)

def intervalKernel (r : ℕ → ℝ) (N : ℕ) (i j : Fin N) :=
  cumulative r (i.val+1) (j.val+1)

theorem interval_gram (r : ℕ → ℝ) (h : ∀ i, 0 ≤ r i)
    (g : ∀ i, r (i+1) ≤ r i) (d : ∀ i, dropR r (i+1) ≤ dropR r i)
    (N : ℕ) : Gram (fun i j => intervalKernel r N i j - dropR r 0) := by
  have q := (rest_gram r h g d N).block (fun i : Fin N => range (i.val+1))
  convert q using 1
  funext n m
  have e : (∑ i ∈ range (n.val+1), ∑ j ∈ range (m.val+1), rest r N i j) =
      ∑ i ∈ range (n.val+1), ∑ j ∈ range (m.val+1),
      (r (offset i j) - dropR r 0 * impulse i * impulse j) := by
    refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
    simp only [mem_range] at hi hj
    exact rest_eq r (by omega) (by omega)
  have one (n : ℕ) : (∑ i ∈ range (n+1), impulse i) = 1 := by
    rw [sum_range_succ']
    simp [impulse]
  rw [e]
  simp only [sum_sub_distrib]
  simp_rw [← mul_sum, one, mul_one]
  rw [← mul_sum, one, mul_one]
  rfl

theorem interval_bound (r : ℕ → ℝ) (h : ∀ i, 0 ≤ r i)
    (g : ∀ i, r (i+1) ≤ r i) (d : ∀ i, dropR r (i+1) ≤ dropR r i)
    {N : ℕ} (x : Fin N → ℝ) :
    dropR r 0 * (∑ i, x i)^2 ≤ form (intervalKernel r N) x := by
  have l := (interval_gram r h g d N).quad univ x
  simp only [mul_sub, sum_sub_distrib] at l
  refine le_trans ?_ (sub_nonneg.mp l)
  apply le_of_eq
  simp only [sq, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem interval_shift (r : ℕ → ℝ) (N : ℕ) (x : Fin N → ℝ) (hx : ∑ i, x i = 0) :
    form (intervalKernel r N) x = form (fun i j => cumulative r i.val j.val) x := by
  let d (i : Fin N) : ℝ := ∑ a ∈ range i.val, r (a+1)
  have q (i j : Fin N) : intervalKernel r N i j =
      cumulative r i.val j.val + (d i+r 0) + d j := by
    unfold intervalKernel cumulative d
    rw [sum_range_succ']
    simp_rw [sum_range_succ' (n:=j.val)]
    simp only [sum_add_distrib,show ∀ a b, offset (a+1) (b+1) = offset a b by
      intro a b; unfold offset; omega,show ∀ a, offset 0 a = a by simp [offset],
      show ∀ a, offset a 0 = a by simp [offset]]
    ring
  have e (i j : Fin N) : x i * x j * intervalKernel r N i j =
      x i * x j * cumulative r i.val j.val + (x i * (d i+r 0)) * x j + x i * (x j * d j) := by
    rw [q]; ring
  unfold form
  simp only [e,sum_add_distrib]
  simp_rw [← mul_sum,hx,mul_zero,sum_const_zero]
  rw [← sum_mul,hx,zero_mul,add_zero,add_zero]

theorem interval_strict (r : ℕ → ℝ) (h : ∀ i, 0 ≤ r i)
    (g : ∀ i, r (i+1) ≤ r i) (d : ∀ i, dropR r (i+1) ≤ dropR r i)
    (p : r 1 < r 0) (N : ℕ) (x : Fin N → ℝ) (hx : x ≠ 0) :
    0 < form (intervalKernel r N) x := by
  induction N with
  | zero => exact (hx (funext (fun i => Fin.elim0 i))).elim
  | succ n ih =>
    by_cases hz : ∑ i, x i = 0
    · have ht : (fun i : Fin n => x i.succ) ≠ 0 := by
        intro e
        have tail : ∀ i : Fin n, x i.succ = 0 := fun i => congrFun e i
        rw [Fin.sum_univ_succ] at hz
        simp only [tail, sum_const_zero, add_zero] at hz
        exact hx (funext (Fin.forall_fin_succ.mpr ⟨hz, tail⟩))
      have z (i : ℕ) : cumulative r i 0 = 0 := by simp [cumulative]
      have z' (i : ℕ) : cumulative r 0 i = 0 := by simp [cumulative]
      rw [interval_shift r _ x hz]
      unfold form
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,z',mul_zero,sum_const_zero,zero_add]
      simp_rw [Fin.sum_univ_succ (n := n) (fun j => x _ * x j * cumulative r _ j.val)]
      simp only [Fin.val_zero,z,mul_zero,zero_add]
      exact ih _ ht
    · exact lt_of_lt_of_le (mul_pos (sub_pos.mpr p) (sq_pos_of_ne_zero hz)) (interval_bound r h g d x)

#print axioms interval_bound
#print axioms interval_strict
#print axioms interval_sum
end
end FractionalCurvature
