import Signed.Cauchy

/-! Specialization of the lattice kernel and comparison of the two circle constants. -/
namespace FractionalCurvature.Signed
noncomputable section
set_option maxHeartbeats 2000000

def mode (n : ℕ) : Freq 1 := fun _ => (n : ℤ)

theorem on_circle (p : ℝ) (i j : ℕ) :
    K p (mode i) (mode j) = cov p i j := by
  have e : ((i:ℤ)-j).natAbs = offset i j := by unfold offset; omega
  simp [K,cov,length_one,mode,e]

theorem circle_constant {p : ℝ} (hp : 0 < p) (hu : p < 2) :
    bound 1 (by decide) p ≤ 1/2 := by
  have hn : mode 1 ≠ 0 := by
    intro h
    have t := congrFun h 0
    simp [mode] at t
  have h := signed_lower (d:=1) (by decide) hp hu (fun _ : Unit => mode 1)
    (fun i j _ => Subsingleton.elim _ _) (fun _ => hn) (fun _ => 1)
  simp [q,coeff,on_circle,cov,offset,Real.zero_rpow hp.ne'] at h
  linarith

theorem cauchy_comparison : bound 1 (by decide) 1 < 1 :=
  lt_of_le_of_lt (circle_constant zero_lt_one one_lt_two) (by norm_num)

#print axioms on_circle
#print axioms circle_constant
#print axioms cauchy_comparison
end
end FractionalCurvature.Signed
