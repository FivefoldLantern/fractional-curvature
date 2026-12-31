import Curvature

/-! Forward differences and the interior locations in the shape argument. -/
namespace FractionalCurvature
noncomputable section
set_option maxHeartbeats 1400000

def orderDerivative (p : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x^p
  | n+1, x => p * orderDerivative (p-1) n x

theorem derivative_step (p : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (orderDerivative p n) (orderDerivative p (n+1) x) x := by
  induction n generalizing p with
  | zero => exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  | succ n ih => exact (ih (p-1)).const_mul p

private theorem diff_regular (p : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x ∨ 0 ≤ p) :
    ContinuousAt (diff p n) x ∧
    (0 < x → HasDerivAt (diff p n) (p * diff (p-1) n x) x) := by
  induction n generalizing x with
  | zero =>
    exact ⟨Real.continuousAt_rpow_const x p (hx.imp_left ne_of_gt),
      fun h => Real.hasDerivAt_rpow_const (Or.inl h.ne')⟩
  | succ n ih =>
    have a := ih (x:=x+1) (hx.imp_left (by intro h; linarith))
    refine ⟨(a.1.comp (f:=fun t : ℝ => t+1) (continuousAt_id.add_const _)).sub (ih hx).1,?_⟩
    intro h
    have t := (a.2 (by linarith)).comp x ((hasDerivAt_id' x).add_const 1)
    rw [mul_one] at t
    change HasDerivAt (fun y => diff p n (y+1) - diff p n y)
      (p * (diff (p-1) n (x+1)-diff (p-1) n x)) x
    rw [mul_sub]
    exact t.sub ((ih hx).2 h)

theorem forward_mean (p : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hp : 0 < x ∨ 0 ≤ p) :
    ∃ y ∈ Set.Ioo x (x+(n+1:ℕ)), diff p (n+1) x = orderDerivative p (n+1) y := by
  have step (q : ℝ) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) (hh : 0 < t ∨ 0 ≤ q) :
      ∃ z ∈ Set.Ioo t (t+1), diff q (m+1) t = q * diff (q-1) m z := by
    obtain ⟨y,hy,h⟩ := exists_hasDerivAt_eq_slope (diff q m)
      (fun s => q * diff (q-1) m s) (a:=t) (b:=t+1) (by linarith)
      (fun s hs => (diff_regular q m (hh.imp_left (fun e => e.trans_le hs.1))).1.continuousWithinAt)
      (fun s hs => (diff_regular q m (Or.inl (ht.trans_lt hs.1))).2 (ht.trans_lt hs.1))
    rw [show t+1-t=1 by ring,div_one] at h
    exact ⟨y,hy,h.symm⟩
  induction n generalizing x p with
  | zero =>
    obtain ⟨y,hy,e⟩ := step p 0 x hx hp
    exact ⟨y,by simpa using hy,e⟩
  | succ n ih =>
    obtain ⟨y,hy,e⟩ := step p (n+1) x hx hp
    have h := hx.trans_lt hy.1
    obtain ⟨z,hz,t⟩ := ih (p-1) h.le (Or.inl h)
    refine ⟨z,⟨hy.1.trans hz.1,?_⟩,by rw [e,t]; rfl⟩
    push_cast at hz ⊢
    linarith [hy.2,hz.2]

theorem edge_increasing : StrictMonoOn (fun t : ℝ => 4*(2:ℝ)^t-(3:ℝ)^t) (Set.Iic 2) := by
  intro x _ y hy hxy
  let g := fun s : ℝ => 4 * (2:ℝ)^s - (3:ℝ)^s
  let h := fun s : ℝ => 4 * (Real.log 2 * (2:ℝ)^s) - Real.log 3 * (3:ℝ)^s
  have der (s : ℝ) : HasDerivAt g (h s) s := by
    have a := HasDerivAt.const_rpow (a := 2) (by norm_num) (hasDerivAt_id' s)
    have b := HasDerivAt.const_rpow (a := 3) (by norm_num) (hasDerivAt_id' s)
    rw [mul_one] at a b
    exact (a.const_mul 4).sub b
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope g h hxy
    (fun s _ => (der s).continuousAt.continuousWithinAt) (fun s _ => der s)
  have a : 9 * Real.log 3 < 16 * Real.log 2 := by
    have l := Real.log_lt_log (x:=(3:ℝ)^9) (y:=(2:ℝ)^16) (by norm_num) (by norm_num)
    rw [Real.log_pow,Real.log_pow] at l
    norm_num at l
    exact l
  have b := Real.rpow_le_rpow_of_exponent_le (x:=(3:ℝ)/2) (by norm_num) (ht.2.le.trans hy)
  rw [Real.div_rpow (by norm_num) (by norm_num),Real.rpow_two] at b
  have u := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) t
  have z : 0 < h t := by
    dsimp [h]
    nlinarith only [mul_lt_mul_of_pos_right a u,
      mul_le_mul_of_nonneg_left ((div_le_iff₀ u).mp b)
        (Real.log_pos (show (1:ℝ)<3 by norm_num)).le]
  rw [e,lt_div_iff₀ (sub_pos.mpr hxy),zero_mul] at z
  exact sub_pos.mp z

#print axioms derivative_step
#print axioms forward_mean
#print axioms edge_increasing
end
end FractionalCurvature
