import Signed.Packing

/-! Recover real powers from exact hundredth-power comparisons. -/
namespace FractionalCurvature.Arith
noncomputable section
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
variable {p lo : ℕ} {f s C : Row}

def order (p : ℕ) : ℝ := (p:ℝ)/100
def scale : ℝ := 2*(D:ℝ)
def level (a : ℕ) := (a:ℝ) / scale

theorem scale_pos : 0 < scale := by norm_num [scale,D]

theorem power_data (h : powers p f = true) {i : ℕ} (hi : i ≤ N) :
    f i ^ 100 ≤ i ^ p * D ^ 100 ∧ i ^ p * D ^ 100 < (f i+1)^100 ∧
    f i ≤ U ∧ f (i-1) ≤ f i := by
  unfold powers at h
  have e := checked h (Nat.lt_succ_of_le hi)
  simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using e

theorem floor_power (h : powers p f = true) {i : ℕ} (hi : i ≤ N) :
    f i ≤ (i:ℝ) ^ order p * D ∧ (i:ℝ) ^ order p * D < f i + 1 := by
  have a : ((i:ℝ) ^ order p * D)^100 = (i:ℝ) ^ p * (D:ℝ)^100 := by
    rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),order,
      show (p:ℝ)/100*↑(100:ℕ) = p by norm_num, Real.rpow_natCast]
  obtain ⟨b,c,_⟩ := power_data h hi
  constructor
  · by_contra! g
    have t := pow_lt_pow_left₀ g (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg i) _) (Nat.cast_nonneg D)) (by decide : 100 ≠ 0)
    rw [a] at t
    exact b.not_gt (by exact_mod_cast t)
  by_contra! g
  have t := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg (f i)) zero_le_one) g 100
  rw [a] at t
  exact c.not_ge (by exact_mod_cast t)

theorem ordered (h : powers p f = true) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    f i ≤ f j := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero hij]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]
    exact le_trans (ih (by omega) (by omega)) (power_data h hj).2.2.2

theorem offset_le (h : powers p f = true) {i j : ℕ} (hi : i < N) (hj : j < N) :
    f (i-j+(j-i)) ≤ f (i+1)+f (j+1) := by
  rcases le_total i j with a|a
  · exact le_trans (ordered h (by omega : i-j+(j-i) ≤ j+1) hj) (Nat.le_add_left _ _)
  exact le_trans (ordered h (by omega : i-j+(j-i) ≤ i+1) hi) (Nat.le_add_right _ _)

theorem r_le (h : powers p f = true) {i j : ℕ} (hi : i < N) (hj : j < N) :
    r f i j ≤ 2*U := by
  unfold r
  rw [two_mul]
  exact le_trans (Nat.sub_le _ _) (Nat.add_le_add
    (power_data h (i:=i+1) hi).2.2.1 (power_data h (i:=j+1) hj).2.2.1)

theorem approx (h : powers p f = true) (i j : Fin N) :
    |scale * modes (order p) N i j - r f i j| ≤ 3 := by
  have a := floor_power h (i:=i.val+1) i.isLt
  have b := floor_power h (i:=j.val+1) j.isLt
  have off (a b : Fin N) : a.val-b.val+(b.val-a.val) ≤ N := by clear h; omega
  have c := floor_power h (i:=i.val-j.val+(j.val-i.val)) (off i j)
  have e : offset (i.val+1) (j.val+1) = i.val-j.val+(j.val-i.val) := by unfold offset; omega
  unfold scale modes cov r
  rw [e,Nat.cast_sub (offset_le h i.isLt j.isLt),Nat.cast_add (f _) (f _)]
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

def testMatrix (p a : ℕ) (i j : Fin N) :=
  let y := scale * modes (order p) N i j
  y^2 - a*y

def rounded (f : Row) (a i j : ℕ) : ℝ := (r f i j : ℝ)^2 - a*(r f i j : ℝ)

theorem approx_test (h : powers p f = true) (ha : lo ≤ U) (i j : Fin N) :
    |testMatrix p lo i j - rounded f lo i j| ≤ (err:ℝ) := by
  let t := scale * modes (order p) N i j
  let y : ℝ := r f i j
  have d : |t-y| ≤ 3 := approx h i j
  have g : y ≤ 2*(U:ℝ) := by unfold y; exact_mod_cast r_le h i.isLt j.isLt
  have b : (lo:ℝ) ≤ U := by exact_mod_cast ha
  have z : 0 ≤ y := by unfold y; positivity
  have w : |t+y-lo| ≤ 4*(U:ℝ)+3 := by
    rw [abs_le] at d ⊢
    constructor <;> linarith only [d.1,d.2,b,g,z,Nat.cast_nonneg (α:=ℝ) lo,Nat.cast_nonneg (α:=ℝ) U]
  change |t^2-lo*t-(y^2-lo*y)| ≤ _
  rw [show t^2-lo*t-(y^2-lo*y) = (t-y)*(t+y-lo) by ring,abs_mul]
  exact (mul_le_mul d w (abs_nonneg _) (by norm_num)).trans (by norm_num [err,U])

#print axioms floor_power
#print axioms approx_test
end
end FractionalCurvature.Arith
