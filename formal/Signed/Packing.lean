import Signed.Arithmetic
import Curvature

/-! Why a single packed dot product certifies an entire matrix row. -/
namespace FractionalCurvature.Arith
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem checked {f : Nat → Bool} {n : ℕ} (h : check f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|a
    · exact e.symm ▸ h.2
    exact ih h.1 a

theorem total_eq (f : Row) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

theorem pack_succ (f : Row) (n : ℕ) :
    pack f (n+1) = pack f n + f n * radix^n := by
  rw [pack,Nat.shiftLeft_eq,radix,pow_mul]

theorem pack_eq (f : Row) (n : ℕ) :
    pack f n = ∑ i ∈ range n, f i * radix^i := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack_succ,ih,sum_range_succ]

theorem radix_pos : 0 < radix := by decide

theorem pack_lt {f : Row} {n : ℕ} (h : ∀ i < n, f i < radix) : pack f n < radix^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    rw [pack_succ,pow_succ]
    calc
      _ < (f n+1) * radix^n := by rw [add_mul,one_mul]; omega
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (h n (by omega))

theorem extract {f : Row} {n : ℕ} (h : ∀ i < n, f i < radix) {i : ℕ} (hi : i < n) :
    digit (pack f n) i = f i := by
  have p := radix_pos
  unfold digit
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  change pack f n / radix^i % radix = f i
  induction n with
  | zero => omega
  | succ n ih =>
    have h' (i) (g : i < n) := h i (by omega)
    rw [pack_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|g
    · rw [Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt (pack_lt h'),
        zero_add,Nat.mod_eq_of_lt (h _ (by omega))]
    have e : radix^n = radix^(n-i-1) * radix * radix^i := by
      rw [← pow_succ,← pow_add,show n-i-1+1+i=n by omega]
    rw [e,← mul_assoc, Nat.add_mul_div_right _ _ (by positivity),← mul_assoc,
      Nat.add_mul_mod_self_right]
    exact ih h' g

theorem repack (z n : ℕ) : pack (digit z) n = z % radix^n := by
  induction n with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    rw [pack_succ,ih,digit,Nat.shiftRight_eq_div_pow,pow_mul]
    change z % radix^n + z / radix^n % radix * radix^n = z % radix^(n+1)
    have a := Nat.mod_add_div z (radix^n)
    have b := Nat.mod_add_div (z / radix^n) radix
    have h : pack (digit z) (n+1) < radix^(n+1) :=
      pack_lt (fun _ _ => Nat.mod_lt _ radix_pos)
    rw [pack_succ,ih,digit,Nat.shiftRight_eq_div_pow,pow_mul] at h
    change z % radix^n + z / radix^n % radix * radix^n < radix^(n+1) at h
    have e : z = z % radix^n + z / radix^n % radix * radix^n +
        (z / radix^n / radix) * radix^(n+1) := by
      rw [pow_succ]
      calc
        z = z % radix^n + radix^n * (z / radix^n) := a.symm
        _ = z % radix^n + radix^n * ((z / radix^n) % radix + radix*(z / radix^n / radix)) :=
          congrArg (fun x => z % radix^n + radix^n*x) b.symm
        _ = _ := by ring
    conv_rhs => rw [e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]

theorem pack_add (u v : Row) : pack (fun j => u j + v j) N = pack u N + pack v N := by
  simp [pack_eq,add_mul,sum_add_distrib]

def dot (C : Row) (i j : ℕ) := ∑ k ∈ range N, gram C i k * gram C j k

theorem dot_pack (C : Row) (b : ∀ k < N, C k < radix^N) (i : ℕ) :
    pack (dot C i) N = innerRow C i := by
  rw [innerRow,total_eq,pack_eq]
  simp only [dot,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  simp only [mul_assoc,← mul_sum]
  unfold gram
  rw [← pack_eq,repack,Nat.mod_eq_of_lt (b _ (mem_range.mp hk))]

theorem packing_comparison {l r : Row} (hl : ∀ j < N, l j < radix)
    (hr : ∀ j < N, r j + 2*err < radix)
    (le : pack r N ≤ pack l N) (h : small (pack l N - pack r N) = true)
    {j : ℕ} (hj : j < N) :
    r j ≤ l j ∧ l j ≤ r j + 2*err := by
  let z := pack l N - pack r N
  have b (j : ℕ) (hj : j < N) : digit z j ≤ 2*err :=
    of_decide_eq_true (checked (f:=fun k => decide (digit z k ≤ 2*err)) h hj)
  have c : z < radix^N := lt_of_le_of_lt (Nat.sub_le _ _) (pack_lt hl)
  have e : pack l N = pack (fun i => r i + digit z i) N := by
    rw [pack_add,repack,Nat.mod_eq_of_lt c]
    exact (Nat.add_sub_of_le le).symm
  have a := extract hl hj
  rw [e,extract (fun i hi => lt_of_le_of_lt (Nat.add_le_add_left (b i hi) (r i)) (hr i hi)) hj] at a
  have t := b j hj
  omega

#print axioms extract
#print axioms packing_comparison
end FractionalCurvature.Arith
