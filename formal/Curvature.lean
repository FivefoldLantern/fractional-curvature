import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval

/-!
Finite real quadratic form proof for the positive modes in Conjecture 5.7
of R. Fontes, arXiv:2602.19192v2. Indices in the input list start at zero;
their actual frequencies are 1, ..., N.
-/

noncomputable section
open Finset
namespace FractionalCurvature
set_option maxHeartbeats 1400000

/- Unit differences of the power function. -/
def diff (p : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => x ^ p
  | n+1 => fun x => diff p n (x+1) - diff p n x

private lemma diff_cont (p : ℝ) (n : ℕ) (x : ℝ) (hx : 0 < x ∨ 0 ≤ p) :
    ContinuousAt (diff p n) x := by
  induction n generalizing x with
  | zero =>
    exact Real.continuousAt_rpow_const x p (hx.imp_left ne_of_gt)
  | succ n ih =>
    have sh : ContinuousAt (fun t : ℝ => t+1) x := continuousAt_id.add_const _
    have aux := (ih (x+1) (hx.imp_left (by intro h; linarith))).comp (f := fun t : ℝ => t+1) sh
    exact aux.sub (ih x hx)

private lemma diff_deriv (p : ℝ) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (diff p n) (p * diff (p-1) n x) x := by
  induction n generalizing x with
  | zero => exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  | succ n ih =>
    have aux := (ih (x+1) (by linarith)).comp x ((hasDerivAt_id' x).add_const 1)
    rw [mul_one] at aux
    change HasDerivAt (fun t => diff p n (t+1) - diff p n t)
      (p * (diff (p-1) n (x+1) - diff (p-1) n x)) x
    rw [mul_sub]
    exact aux.sub (ih x hx)

private lemma step (p : ℝ) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hp : 0 < x ∨ 0 ≤ p) :
    ∃ y : ℝ, 0 < y ∧ diff p (n+1) x = p * diff (p-1) n y := by
  obtain ⟨y,hy,h⟩ := exists_hasDerivAt_eq_slope (diff p n)
    (fun t => p * diff (p-1) n t) (a := x) (b := x+1) (by linarith)
    (fun t ht => (diff_cont p n t (hp.imp_left (fun h => lt_of_lt_of_le h ht.1))).continuousWithinAt)
    (fun t ht => diff_deriv p n t (lt_of_le_of_lt hx ht.1))
  refine ⟨y, lt_of_le_of_lt hx hy.1, ?_⟩
  rw [show x+1-x = 1 by ring, div_one] at h
  exact h.symm

private lemma signs {p x : ℝ} (h : 1 < p) (u : p < 2) (a : 0 ≤ x) :
    0 < diff p 2 x ∧ diff p 3 x < 0 ∧ 0 < diff p 4 x := by
  have second (n : ℕ) : ∃ z : ℝ, 0 < z ∧
      diff p (n+2) x = p * ((p-1) * diff (p-1-1) n z) := by
    obtain ⟨y,hy,hu⟩ := step p (n+1) x a (Or.inr (by linarith))
    obtain ⟨z,hz,hv⟩ := step (p-1) n y hy.le (Or.inl hy)
    exact ⟨z,hz,by rw [hu,hv]⟩
  have hp : 0 < p := by linarith
  have hp' : 0 < p-1 := by linarith
  have hp'' : p-1-1 < 0 := by linarith
  have hp''' : p-1-1-1 < 0 := by linarith
  refine ⟨?_,?_,?_⟩
  · obtain ⟨z,hz,e⟩ := second 0
    change diff p (0+2) x > 0
    rw [e, diff]
    exact mul_pos hp (mul_pos hp' (Real.rpow_pos_of_pos hz _))
  · obtain ⟨z,hz,e⟩ := second 1
    obtain ⟨y,hy,f⟩ := step (p-1-1) 0 z hz.le (Or.inl hz)
    change diff p (1+2) x < 0
    rw [e, f, diff]
    exact mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg hp'
      (mul_neg_of_neg_of_pos hp'' (Real.rpow_pos_of_pos hy _)))
  · obtain ⟨z,hz,e⟩ := second 2
    obtain ⟨y,hy,f⟩ := step (p-1-1) 1 z hz.le (Or.inl hz)
    obtain ⟨t,ht,g⟩ := step (p-1-1-1) 0 y hy.le (Or.inl hy)
    change diff p (2+2) x > 0
    rw [e, f, g, diff]
    exact mul_pos hp (mul_pos hp' (mul_pos_of_neg_of_neg hp''
      (mul_neg_of_neg_of_pos hp''' (Real.rpow_pos_of_pos ht _))))

private lemma edge {p : ℝ} (u : p < 2) :
    4 * (2:ℝ)^p - (3:ℝ)^p < 7 := by
  let g := fun s : ℝ => 4 * (2:ℝ)^s - (3:ℝ)^s
  let h := fun s : ℝ => 4 * (Real.log 2 * (2:ℝ)^s) - Real.log 3 * (3:ℝ)^s
  have der (s : ℝ) : HasDerivAt g (h s) s := by
    have a := HasDerivAt.const_rpow (a := 2) (by norm_num) (hasDerivAt_id' s)
    have b := HasDerivAt.const_rpow (a := 3) (by norm_num) (hasDerivAt_id' s)
    rw [mul_one] at a b
    exact (a.const_mul 4).sub b
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope g h u
    (fun s _ => (der s).continuousAt.continuousWithinAt) (fun s _ => der s)
  have logb : 9 * Real.log 3 < 16 * Real.log 2 := by
    have l := Real.log_lt_log (x := (3:ℝ)^9) (y := (2:ℝ)^16) (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at l
    norm_num at l
    exact l
  have ratio := Real.rpow_le_rpow_of_exponent_le (x := (3:ℝ)/2) (by norm_num) ht.2.le
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_two] at ratio
  have tp := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) t
  have ab := (div_le_iff₀ tp).mp ratio
  have htpos : 0 < h t := by
    dsimp [h]
    nlinarith only [mul_lt_mul_of_pos_right logb tp, mul_le_mul_of_nonneg_left ab
      (Real.log_pos (show (1:ℝ) < 3 by norm_num)).le]
  rw [e] at htpos
  have l := (lt_div_iff₀ (sub_pos.mpr u)).mp htpos
  dsimp [g] at l
  rw [Real.rpow_two, Real.rpow_two] at l
  linarith

def seq (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => diff p 2 k / 2

def gap (p : ℝ) := 2 - (2:ℝ)^(p-1)

theorem gap_pos {p : ℝ} (u : p < 2) : 0 < gap p := by
  have l := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (show p-1 < 1 by linarith)
  rw [Real.rpow_one] at l
  exact sub_pos.mpr l

theorem first_gap {p : ℝ} (h : 1 < p) : seq p 0 - seq p 1 = gap p := by
  have hp : p ≠ 0 := by linarith
  simp [seq, diff, gap, Real.zero_rpow hp, Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
  norm_num
  ring

theorem shape {p : ℝ} (h : 1 < p) (u : p < 2) (k : ℕ) :
    0 < seq p k ∧ seq p (k+1) < seq p k ∧
    seq p (k+1) - seq p (k+2) < seq p k - seq p (k+1) := by
  cases k with
  | zero =>
    refine ⟨by norm_num [seq], sub_pos.mp (by rw [first_gap h]; exact gap_pos u), ?_⟩
    have hp : p ≠ 0 := by linarith
    simp [seq, diff, Real.zero_rpow hp]
    norm_num
    linarith [edge u]
  | succ k =>
    have s := signs h u (show 0 ≤ (k:ℝ) by positivity)
    simp only [seq, Nat.cast_succ, diff] at s ⊢
    exact ⟨by linarith [s.1], by linarith [s.2.1], by linarith [s.2.2]⟩

/- The cone generated by positive multiples of real rank-one kernels. -/
inductive Gram {I : Type} : (I → I → ℝ) → Prop where
  | atom (a : ℝ) (ha : 0 ≤ a) (v : I → ℝ) : Gram (fun i j => a * v i * v j)
  | add {K L : I → I → ℝ} (h : Gram K) (h' : Gram L) : Gram (fun i j => K i j + L i j)

namespace Gram
variable {I J : Type} {K L : I → I → ℝ}

lemma const (a : ℝ) (ha : 0 ≤ a) : Gram (fun _ _ : I => a) := by
  simpa using (atom a ha (fun _ : I => 1))

lemma reindex (h : Gram K) (u : J → I) (w : J → ℝ) :
    Gram (fun i j => w i * w j * K (u i) (u j)) := by
  induction h with
  | atom a ha v =>
    convert atom a ha (fun i => w i * v (u i)) using 1
    funext i j
    ring
  | add _ _ e f => simpa only [mul_add] using (show Gram _ from e.add f)

lemma product (h : Gram K) (h' : Gram L) : Gram (fun i j => K i j * L i j) := by
  induction h with
  | atom a ha v =>
    induction h' with
    | atom b hb u =>
      convert atom (a*b) (mul_nonneg ha hb) (fun i => v i * u i) using 1
      funext i j
      ring
    | add _ _ e f => simpa only [mul_add] using (show Gram _ from e.add f)
  | add _ _ e f => simpa only [add_mul] using (show Gram _ from e.add f)

lemma many (s : Finset ℕ) (F : ℕ → I → I → ℝ) (h : ∀ k, Gram (F k)) :
    Gram (fun i j => ∑ k ∈ s, F k i j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (I := I) 0 le_rfl)
  | insert k s hk ih => simpa only [sum_insert hk] using ((h k).add ih)

lemma block (h : Gram K) (s : J → Finset I) :
    Gram (fun i j => ∑ a ∈ s i, ∑ b ∈ s j, K a b) := by
  induction h with
  | atom a ha v =>
    convert atom a ha (fun i => ∑ k ∈ s i, v k) using 1
    funext i j
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
  | add _ _ e f => simpa only [sum_add_distrib] using (show Gram _ from e.add f)

lemma quad (h : Gram K) (s : Finset I) (x : I → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, x i * x j * K i j := by
  induction h with
  | atom a ha v =>
    have he : 0 ≤ a * (∑ i ∈ s, x i * v i)^2 := mul_nonneg ha (sq_nonneg _)
    refine le_of_le_of_eq he ?_
    simp only [sq, sum_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  | add _ _ e f => simpa only [mul_add, sum_add_distrib] using add_nonneg e f

end Gram

/- A decreasing profile evaluated at the larger index gives a nested
   sum of squares. Clipping is only used to keep this sum finite. -/
def nested (r : ℕ → ℝ) (N i j : ℕ) := r (min N (max i j))

lemma nested_gram (r : ℕ → ℝ) (a : ∀ i, 0 ≤ r i)
    (b : ∀ i, r (i+1) ≤ r i) (N : ℕ) : Gram (nested r N) := by
  have e : nested r N = fun i j => r N +
      ∑ k ∈ range N, ((r k - r (k+1)) * (if i ≤ k then 1 else 0) *
          (if j ≤ k then 1 else 0)) := by
    funext i j
    induction N with
    | zero => simp [nested]
    | succ n ih =>
      unfold nested at *
      rw [sum_range_succ]
      by_cases h : max i j ≤ n
      · obtain ⟨hi,hj⟩ := max_le_iff.mp h
        rw [if_pos hi, if_pos hj, min_eq_right (by omega : max i j ≤ n+1)]
        rw [min_eq_right h] at ih
        linarith
      · rw [min_eq_left (by omega : n+1 ≤ max i j)]
        rw [min_eq_left (by omega : n ≤ max i j)] at ih
        by_cases hi : i ≤ n
        · rw [if_neg (by omega : ¬ j ≤ n)]
          linarith
        · rw [if_neg hi]
          simp only [mul_zero,zero_mul,add_zero]
          linarith
  rw [e]
  exact (Gram.const _ (a N)).add (Gram.many _ _ fun k =>
    Gram.atom _ (sub_nonneg.mpr (b k)) (fun i => if i ≤ k then 1 else 0))

def dropR (r : ℕ → ℝ) (k : ℕ) := r k - r (k+1)
def offset (i j : ℕ) := max i j - min i j
def impulse (i : ℕ) : ℝ := if i = 0 then 1 else 0

def slab (r : ℕ → ℝ) (N k i j : ℕ) : ℝ :=
  (if k < i then 1 else 0) * (if k < j then 1 else 0) *
    nested (dropR r) N (i-(k+1)) (j-(k+1))

def rest (r : ℕ → ℝ) (N i j : ℕ) : ℝ :=
  nested (fun t => r (max 1 t)) N i j + ∑ k ∈ range N, slab r N k i j

theorem rest_gram (r : ℕ → ℝ) (a : ∀ i, 0 ≤ r i)
    (b : ∀ i, r (i+1) ≤ r i) (d : ∀ i, dropR r (i+1) ≤ dropR r i) (N : ℕ) :
    Gram (rest r N) := by
  have l : Gram (nested (fun t => r (max 1 t)) N) := by
    apply nested_gram _ (fun i => a _)
    intro i
    cases i with
    | zero => exact le_rfl
    | succ i =>
      rw [max_eq_right (by omega : 1 ≤ i+1+1), max_eq_right (by omega : 1 ≤ i+1)]
      exact b _
  have m := nested_gram (dropR r) (fun i => sub_nonneg.mpr (b i)) d N
  exact l.add (Gram.many (range N) (slab r N) (fun k =>
    m.reindex (fun i : ℕ => i-(k+1)) (fun i => if k < i then 1 else 0)))

private lemma peel (r : ℕ → ℝ) (l m : ℕ) (h : l ≤ m) :
    (∑ k ∈ range l, dropR r (m-(k+1))) = r (m-l) - r m := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih (by omega), dropR, show m-(n+1)+1 = m-n by omega]
    ring

lemma rest_eq (r : ℕ → ℝ) {N i j : ℕ} (hi : i < N) (hj : j < N) :
    rest r N i j = r (offset i j) - dropR r 0 * impulse i * impulse j := by
  have step : (∑ k ∈ range N, slab r N k i j) =
      ∑ k ∈ range (min i j), dropR r (max i j-(k+1)) := by
    rw [← sum_subset (s₁ := range (min i j)) (range_mono (by omega : min i j ≤ N))
        (f := fun k => slab r N k i j) (by
          intro k hk hn
          simp only [mem_range] at hn
          unfold slab
          by_cases h : k < i
          · simp [show ¬k < j by omega]
          · simp [h])]
    apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    unfold slab nested
    rw [if_pos (by omega : k < i), if_pos (by omega : k < j), one_mul, one_mul,
        min_eq_right (by omega : max (i-(k+1)) (j-(k+1)) ≤ N),
        show max (i-(k+1)) (j-(k+1)) = max i j-(k+1) by omega]
  unfold rest nested offset impulse
  rw [step, peel _ _ _ (by omega), min_eq_right (by omega : max i j ≤ N)]
  by_cases h : max i j = 0
  · simp [show i = 0 by omega,show j = 0 by omega,dropR]
  · dsimp only
    rw [max_eq_right (by omega : 1 ≤ max i j)]
    by_cases l : i = 0
    · rw [if_neg (by omega : j ≠ 0)]
      ring
    · rw [if_neg l]
      ring

/- Passing from increments to partial sums. -/
def cov (p : ℝ) (i j : ℕ) : ℝ :=
  ((i : ℝ)^p + (j : ℝ)^p - (offset i j : ℝ)^p) / 2

lemma cov_swap (p : ℝ) (i j : ℕ) : cov p i j = cov p j i := by
  unfold cov offset
  rw [max_comm, min_comm, add_comm]

private lemma inc_le {p : ℝ} (h : 1 < p) {i j : ℕ} (le : i ≤ j) :
    cov p (i+1) (j+1) - cov p (i+1) j - (cov p i (j+1) - cov p i j) =
    seq p (offset i j) := by
  unfold cov offset
  rcases (Nat.exists_eq_add_of_le le) with ⟨k,rfl⟩
  have hp : p ≠ 0 := by linarith
  cases k with
  | zero =>
    rw [show max (i+1) (i+0+1) - min (i+1) (i+0+1) = 0 by omega,
        show max (i+1) (i+0) - min (i+1) (i+0) = 1 by omega,
        show max i (i+0+1) - min i (i+0+1) = 1 by omega,
        show max i (i+0) - min i (i+0) = 0 by omega]
    simp [seq, Real.zero_rpow hp]
    ring
  | succ k =>
    rw [show max (i+1) (i+(k+1)+1) - min (i+1) (i+(k+1)+1) = k+1 by omega,
        show max (i+1) (i+(k+1)) - min (i+1) (i+(k+1)) = k by omega,
        show max i (i+(k+1)+1) - min i (i+(k+1)+1) = k+1+1 by omega,
        show max i (i+(k+1)) - min i (i+(k+1)) = k+1 by omega]
    simp only [seq, diff, Nat.cast_succ]
    ring

lemma inc {p : ℝ} (h : 1 < p) (i j : ℕ) :
    seq p (offset i j) =
    cov p (i+1) (j+1) - cov p (i+1) j - (cov p i (j+1) - cov p i j) := by
  rcases le_total i j with l|l
  · exact (inc_le h l).symm
  · rw [show offset i j = offset j i by unfold offset; omega, ← inc_le h l,
        cov_swap p (j+1) (i+1), cov_swap p (j+1) i, cov_swap p j (i+1), cov_swap p j i]
    ring

lemma total {p : ℝ} (h : 1 < p) (n m : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range m, seq p (offset i j)) = cov p n m := by
  have hp : p ≠ 0 := by linarith
  have z (i : ℕ) : cov p i 0 = 0 := by simp [cov, offset, Real.zero_rpow hp]
  have row (i : ℕ) :
      (∑ j ∈ range m, seq p (offset i j)) = cov p (i+1) m - cov p i m := by
    simp only [inc h]
    rw [sum_sub_distrib, sum_range_sub (cov p (i+1)), sum_range_sub (cov p i), z, z]
    ring
  simp only [row]
  rw [sum_range_sub (fun i => cov p i m), cov_swap p 0 m, z, sub_zero]

lemma accumulated {p : ℝ} (h : 1 < p) {N n m : ℕ} (hn : n < N) (hm : m < N) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (m+1), rest (seq p) N i j) =
    cov p (n+1) (m+1) - gap p := by
  have eq : (∑ i ∈ range (n+1), ∑ j ∈ range (m+1), rest (seq p) N i j) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (m+1),
      (seq p (offset i j) - gap p * impulse i * impulse j) := by
    refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
    simp only [mem_range] at hi hj
    rw [rest_eq _ (by omega : i < N) (by omega : j < N),dropR,first_gap h]
  rw [eq]
  simp only [sum_sub_distrib]
  rw [total h]
  have one (n : ℕ) : (∑ i ∈ range (n+1), impulse i) = 1 := by
    rw [sum_range_succ']
    simp [impulse]
  simp_rw [← mul_sum, one, mul_one]
  rw [← mul_sum, one, mul_one]

def modes (p : ℝ) (N : ℕ) (i j : Fin N) := cov p (i.val+1) (j.val+1)

theorem subtract_constant {p : ℝ} (h : 1 < p) (u : p < 2) (N : ℕ) :
    Gram (fun i j => modes p N i j - gap p) := by
  have sr := rest_gram (seq p) (fun i => (shape h u i).1.le)
    (fun i => (shape h u i).2.1.le) (fun i => (shape h u i).2.2.le) N
  have s := sr.block (fun i : Fin N => range (i.val+1))
  convert s using 1
  funext i j
  exact (accumulated h i.isLt j.isLt).symm

theorem schur_bound {p : ℝ} (h : 1 < p) (u : p < 2) (N : ℕ) :
    Gram (fun i j => (modes p N i j)^2 - gap p * modes p N i j) := by
  have s := subtract_constant h u N
  have v : Gram (modes p N) := by
    simpa using s.add (Gram.const (gap p) (gap_pos u).le)
  convert v.product s using 1
  funext i j
  ring

def form {N : ℕ} (K : Fin N → Fin N → ℝ) (x : Fin N → ℝ) :=
  ∑ i, ∑ j, x i * x j * K i j

theorem uniform_lower_bound (p : ℝ) (h : 1 < p) (u : p < 2) :
    0 < gap p ∧ ∀ (N : ℕ) (x : Fin N → ℝ),
      gap p * form (modes p N) x ≤ form (fun i j => (modes p N i j)^2) x := by
  refine ⟨gap_pos u, fun N x => ?_⟩
  have s := (schur_bound h u N).quad univ x
  simp only [mul_sub, sum_sub_distrib] at s
  refine le_trans ?_ (sub_nonneg.mp s)
  unfold form
  simp only [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/- A direct proof of strict positivity, so that taking the infimum
   does not require putting a nonzero-denominator condition in the definition. -/
lemma common_part {p : ℝ} (h : 1 < p) (u : p < 2) {N : ℕ} (x : Fin N → ℝ) :
    gap p * (∑ i, x i)^2 ≤ form (modes p N) x := by
  have l := (subtract_constant h u N).quad univ x
  simp only [mul_sub, sum_sub_distrib] at l
  refine le_trans ?_ (sub_nonneg.mp l)
  apply le_of_eq
  simp only [sq, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma shift (p : ℝ) (N : ℕ) (x : Fin N → ℝ) (hx : ∑ i, x i = 0) :
    form (modes p N) x = form (fun i j => cov p i.val j.val) x := by
  let d (i : Fin N) : ℝ := (((i.val:ℝ)+1)^p - (i.val:ℝ)^p)/2
  have e (i j : Fin N) : x i * x j * modes p N i j =
      x i * x j * cov p i.val j.val + (x i * d i) * x j + x i * (x j * d j) := by
    unfold modes cov d
    rw [show offset (i.val+1) (j.val+1) = offset i.val j.val by unfold offset; omega]
    simp only [Nat.cast_succ]
    ring
  unfold form
  simp only [e, sum_add_distrib]
  simp_rw [← mul_sum, hx, mul_zero, sum_const_zero]
  rw [← sum_mul, hx, zero_mul,add_zero,add_zero]

theorem positive_definite {p : ℝ} (h : 1 < p) (u : p < 2) (N : ℕ)
    (x : Fin N → ℝ) (hx : x ≠ 0) : 0 < form (modes p N) x := by
  induction N with
  | zero =>
    exact (hx (funext (fun i => Fin.elim0 i))).elim
  | succ n ih =>
    by_cases hz : ∑ i, x i = 0
    · have ht : (fun i : Fin n => x i.succ) ≠ 0 := by
        intro e
        have tail : ∀ i : Fin n, x i.succ = 0 := fun i => congrFun e i
        rw [Fin.sum_univ_succ] at hz
        simp only [tail, sum_const_zero, add_zero] at hz
        exact hx (funext (Fin.forall_fin_succ.mpr ⟨hz, tail⟩))
      have hp : p ≠ 0 := by linarith
      have z (i : ℕ) : cov p i 0 = 0 := by simp [cov, offset, Real.zero_rpow hp]
      have z' (i : ℕ) : cov p 0 i = 0 := by rw [cov_swap]; exact z _
      rw [shift p _ x hz]
      unfold form
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,z',mul_zero,sum_const_zero,zero_add]
      simp_rw [Fin.sum_univ_succ (n := n) (fun j => x _ * x j * cov p _ j.val)]
      simp only [Fin.val_zero,z,mul_zero,zero_add]
      exact ih _ ht
    · exact lt_of_lt_of_le (mul_pos (gap_pos u) (sq_pos_of_ne_zero hz)) (common_part h u x)

/-- Rayleigh quotients on all finite positive-frequency subspaces. -/
def quotients (p : ℝ) : Set ℝ :=
  {q | ∃ (N : ℕ) (x : Fin N → ℝ), x ≠ 0 ∧
      q = form (fun i j => (modes p N i j)^2) x / form (modes p N) x}

def curvature (p : ℝ) := sInf (quotients p)

lemma first_trial {p : ℝ} (h : 1 < p) : 1 ∈ quotients p := by
  have hp : p ≠ 0 := by linarith
  refine ⟨1, fun _ => 1, fun e => one_ne_zero (congrFun e 0), ?_⟩
  norm_num [form, Fin.sum_univ_one, modes, cov, offset, Real.zero_rpow hp]

lemma second_trial {p : ℝ} (h : 1 < p) : (2:ℝ)^p * gap p ∈ quotients p := by
  have hp : p ≠ 0 := by linarith
  let a := (2:ℝ)^p
  let x : Fin 2 → ℝ := fun i => if i = 0 then -a else 1
  have hn : x ≠ 0 := by
    intro e
    have ht := congrFun e 1
    norm_num [x] at ht
  have e00 : modes p 2 0 0 = 1 := by
    norm_num [modes, cov, offset, Real.zero_rpow hp]
  have e01 : modes p 2 0 1 = a/2 := by
    norm_num [modes, cov, offset, a]
  have e10 : modes p 2 1 0 = a/2 := by
    rw [← e01]; exact cov_swap p _ _
  have e11 : modes p 2 1 1 = a := by
    norm_num [modes, cov, offset, a, Real.zero_rpow hp]
  have den : form (modes p 2) x = a := by
    norm_num [form, Fin.sum_univ_two, e00, e01, e10, e11, x]
    ring
  have num : form (fun i j => (modes p 2 i j)^2) x = a * gap p * a := by
    have g : gap p = 2 - a/2 := by
      rw [gap,Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
    rw [g]
    norm_num [form, Fin.sum_univ_two, e00, e01, e10, e11, x]
    ring
  refine ⟨2,x,hn,?_⟩
  rw [num,den,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) p).ne']

/-- Fontes, Conjecture 5.7, with a quantitative lower and upper bound. -/
theorem two_sided (p : ℝ) (h : 1 < p) (u : p < 2) :
    0 < gap p ∧ gap p ≤ curvature p ∧ curvature p ≤ min 1 ((2:ℝ)^p * gap p) := by
  have bound : gap p ∈ lowerBounds (quotients p) := by
    rintro _ ⟨N,x,hx,rfl⟩
    exact (le_div_iff₀ (positive_definite h u N x hx)).mpr
      ((uniform_lower_bound p h u).2 N x)
  exact ⟨gap_pos u, le_csInf ⟨1,first_trial h⟩ bound,
    le_min (csInf_le ⟨_,bound⟩ (first_trial h)) (csInf_le ⟨_,bound⟩ (second_trial h))⟩

theorem conjecture_5_7 (p : ℝ) (h : 1 < p) (u : p < 2) : 0 < curvature p :=
  lt_of_lt_of_le (gap_pos u) (two_sided p h u).2.1

/- The original complex Rayleigh quotient and the cutoff limit. -/
def herm {N : ℕ} (K : Fin N → Fin N → ℝ) (z : Fin N → ℂ) : ℝ :=
  (∑ i, ∑ j, (starRingEnd ℂ) (z i) * z j * (K i j : ℂ)).re

lemma herm_split {N : ℕ} (K : Fin N → Fin N → ℝ) (z : Fin N → ℂ) :
    herm K z = form K (fun i => (z i).re) + form K (fun i => (z i).im) := by
  unfold herm form
  simp only [Complex.re_sum,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,neg_mul,sub_neg_eq_add,
    add_mul,sum_add_distrib]

lemma real_trial {N : ℕ} (K : Fin N → Fin N → ℝ) (x : Fin N → ℝ) :
    herm K (fun i => (x i : ℂ)) = form K x := by
  simp [herm_split,form]

lemma herm_pos {p : ℝ} (h : 1 < p) (u : p < 2) (N : ℕ)
    (z : Fin N → ℂ) (hz : z ≠ 0) : 0 < herm (modes p N) z := by
  have nn (x : Fin N → ℝ) : 0 ≤ form (modes p N) x :=
    le_trans (mul_nonneg (gap_pos u).le (sq_nonneg _)) (common_part h u x)
  rw [herm_split]
  by_cases e : (fun i => (z i).re) = 0
  · have f : (fun i => (z i).im) ≠ 0 :=
      fun v => hz (funext fun i => Complex.ext (congrFun e i) (congrFun v i))
    exact add_pos_of_nonneg_of_pos (nn _) (positive_definite h u N _ f)
  · exact add_pos_of_pos_of_nonneg (positive_definite h u N _ e) (nn _)

def values (p : ℝ) (N : ℕ) : Set ℝ :=
  {q | ∃ z : Fin N → ℂ, z ≠ 0 ∧
      q = herm (fun i j => (modes p N i j)^2) z / herm (modes p N) z}

lemma embed {p : ℝ} {N : ℕ} {x : Fin N → ℝ} (hx : x ≠ 0) :
    form (fun i j => (modes p N i j)^2) x / form (modes p N) x ∈ values p N := by
  refine ⟨fun i => (x i : ℂ), ?_, by rw [real_trial,real_trial]⟩
  intro e
  apply hx
  funext i
  have v := congrFun e i
  simpa using v

lemma next_cutoff (p : ℝ) (N : ℕ) : values p N ⊆ values p (N+1) := by
  rintro _ ⟨z,hz,rfl⟩
  let w : Fin (N+1) → ℂ := Fin.snoc z 0
  have eq (K : ℕ → ℕ → ℝ) :
      herm (fun i j => K i.val j.val) w = herm (fun i j => K i.val j.val) z := by
    unfold herm
    rw [Fin.sum_univ_castSucc]
    simp only [w,Fin.snoc_last, map_zero, zero_mul,sum_const_zero,add_zero,Fin.snoc_castSucc]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    rw [Fin.sum_univ_castSucc]
    simp
  refine ⟨w, ?_, ?_⟩
  · intro e
    apply hz
    funext i
    have q := congrFun e i.castSucc
    simpa [w] using q
  · exact congrArg₂ (· / ·) (eq (fun i j => (cov p (i+1) (j+1))^2)).symm
      (eq (fun i j => cov p (i+1) (j+1))).symm

lemma values_bound {p : ℝ} (h : 1 < p) (u : p < 2) (N : ℕ) :
    curvature p ∈ lowerBounds (values p N) := by
  have bdd : BddBelow (quotients p) := by
    refine ⟨gap p, ?_⟩
    rintro _ ⟨n,x,hx,rfl⟩
    exact (le_div_iff₀ (positive_definite h u n x hx)).mpr ((uniform_lower_bound p h u).2 n x)
  have part (x : Fin N → ℝ) :
      curvature p * form (modes p N) x ≤ form (fun i j => (modes p N i j)^2) x := by
    by_cases e : x = 0
    · simp [e,form]
    · exact (le_div_iff₀ (positive_definite h u N x e)).mp
        (csInf_le bdd (show _ ∈ quotients p from ⟨N,x,e,rfl⟩))
  rintro _ ⟨z,hz,rfl⟩
  apply (le_div_iff₀ (herm_pos h u N z hz)).mpr
  rw [herm_split,herm_split,mul_add]
  exact add_le_add (part _) (part _)

/-- The cutoff indexed by n uses exactly the frequencies 1 through n+1. -/
def finiteCurvature (p : ℝ) (n : ℕ) := sInf (values p (n+1))

theorem cutoff_limit (p : ℝ) (h : 1 < p) (u : p < 2) :
    Filter.Tendsto (finiteCurvature p) Filter.atTop (nhds (curvature p)) ∧
    0 < curvature p := by
  have ne (n : ℕ) : (values p (n+1)).Nonempty := by
    refine ⟨_, embed (x := fun _ => 1) ?_⟩
    exact fun e => one_ne_zero (congrFun e 0)
  have low := values_bound h u
  have dec : Antitone (finiteCurvature p) := by
    apply antitone_nat_of_succ_le
    intro n
    apply le_csInf (ne n)
    intro a ha
    exact csInf_le ⟨_,low _⟩ (next_cutoff p _ ha)
  refine ⟨tendsto_atTop_isGLB dec ⟨?_,?_⟩, conjecture_5_7 p h u⟩
  · rintro _ ⟨n,rfl⟩
    exact le_csInf (ne n) (fun _ he => low _ he)
  · intro a ha
    apply le_csInf (show (quotients p).Nonempty from ⟨1,first_trial h⟩)
    rintro _ ⟨N,x,hx,rfl⟩
    cases N with
    | zero => exact (hx (funext (fun i => Fin.elim0 i))).elim
    | succ n =>
      exact le_trans (ha (Set.mem_range_self n)) (csInf_le ⟨_,low _⟩ (embed hx))

/-- Explicit comparison constants for the order assertion of Theorem 1.1.
Both bounds hold throughout the open interval, not just near the endpoint. -/
theorem linear_decay (p : ℝ) (hp : 1 < p) (hu : p < 2) :
    0 < Real.log 2 ∧
    Real.log 2 * (2-p) ≤ curvature p ∧
    curvature p ≤ (8 * Real.log 2) * (2-p) := by
  have hlog := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  let g := fun s : ℝ => (2:ℝ)^s
  let h := fun s : ℝ => Real.log 2 * (2:ℝ)^s
  have der (s : ℝ) : HasDerivAt g (h s) s := by
    have a := HasDerivAt.const_rpow (a := 2) (by norm_num) (hasDerivAt_id' s)
    rw [mul_one] at a
    exact a
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope g h (show p-1 < 1 by linarith)
    (fun s _ => (der s).continuousAt.continuousWithinAt) (fun s _ => der s)
  have pos : 0 < 2-p := sub_pos.mpr hu
  have lo := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num)
    (show (0:ℝ) ≤ t from le_trans (by linarith) ht.1.le)
  have hi := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) ht.2.le
  rw [Real.rpow_zero] at lo
  rw [Real.rpow_one] at hi
  have val : h t * (2-p) = gap p := by
    dsimp [g] at e
    rw [Real.rpow_one, show 1-(p-1) = 2-p by ring] at e
    exact (eq_div_iff pos.ne').mp e
  obtain ⟨gpos,hlo,hhi⟩ := two_sided p hp hu
  refine ⟨hlog, le_trans ?_ hlo, le_trans (le_trans hhi (min_le_right _ _)) ?_⟩
  · rw [← val]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hlog.le lo) pos.le
  · have bp := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) hu.le
    rw [Real.rpow_two] at bp
    refine le_trans (mul_le_mul_of_nonneg_right bp gpos.le) ?_
    rw [← val]
    have hh : h t ≤ Real.log 2 * 2 := mul_le_mul_of_nonneg_left hi hlog.le
    linarith only [mul_le_mul_of_nonneg_right hh pos.le]

#print axioms FractionalCurvature.linear_decay
#print axioms FractionalCurvature.uniform_lower_bound
#print axioms FractionalCurvature.positive_definite
#print axioms FractionalCurvature.two_sided
#print axioms FractionalCurvature.conjecture_5_7
#print axioms FractionalCurvature.herm_pos
#print axioms FractionalCurvature.cutoff_limit

end FractionalCurvature
