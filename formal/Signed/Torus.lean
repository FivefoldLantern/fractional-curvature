import Signed.Polynomial

/-! Periodicity on the torus, including the product and iterated forms. -/
namespace FractionalCurvature.Signed
noncomputable section
open MeasureTheory Real ComplexConjugate
open scoped RealInnerProductSpace
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {d : ℕ}

theorem wave_periodic (n k : Freq d) (x : E d) :
    wave n (x + (2*π) • vec k) = wave n x := by
  let a : ℤ := ∑ i, k i * n i
  have e : ⟪vec n,vec k⟫ = (a:ℝ) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct,vec,dotProduct,a]
  unfold wave phase
  rw [inner_add_right,real_inner_smul_right,e]
  push_cast
  rw [add_mul,Complex.exp_add,show ((2:ℂ)*π*a)*Complex.I = a*(2*π*Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem torus (p : ℝ) (S : Finset (Freq d)) (v w : Coeff d) (k : Freq d) (x : E d) :
    evalPoly S v (x+(2*π) • vec k) = evalPoly S v x ∧
    evalPoly S (L p v) (x+(2*π) • vec k) = evalPoly S (L p v) x ∧
    Gamma p S v w (x+(2*π) • vec k) = Gamma p S v w x ∧
    Gamma2 p S v w (x+(2*π) • vec k) = Gamma2 p S v w x := by
  simp [Gamma2,Gamma,evalPair,evalPoly,wave_periodic]

#print axioms torus
end
end FractionalCurvature.Signed
