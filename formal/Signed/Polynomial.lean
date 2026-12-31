import Signed.Schur

/-! Trigonometric polynomials. Products use the uncollected double Fourier
sum, so equal frequencies need no arbitrary ordering. -/
namespace FractionalCurvature.Signed
noncomputable section
open MeasureTheory Real ComplexConjugate
open scoped RealInnerProductSpace
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {d : ℕ}

abbrev Coeff (d : ℕ) := Freq d → ℂ
def eigen (p : ℝ) (n : Freq d) : ℂ := -(‖vec n‖^p : ℝ)
def L (p : ℝ) (v : Coeff d) : Coeff d := fun n => eigen p n * v n
def evalPoly (S : Finset (Freq d)) (v : Coeff d) (x : E d) :=
  ∑ n ∈ S, v n * wave n x

def evalPair (S : Finset (Freq d)) (b : Freq d → Freq d → ℂ) (x : E d) :=
  ∑ n ∈ S, ∑ m ∈ S, b n m * wave (m-n) x

def pairL (p : ℝ) (b : Freq d → Freq d → ℂ) (n m : Freq d) := eigen p (m-n) * b n m
def prod (v w : Coeff d) (n m : Freq d) := conj (v n)*w m
def carr (p : ℝ) (v w : Coeff d) (n m : Freq d) :=
  (pairL p (prod v w) n m - prod (L p v) w n m - prod v (L p w) n m)/2

def Gamma (p : ℝ) (S : Finset (Freq d)) (v w : Coeff d) (x : E d) :=
  evalPair S (carr p v w) x

def Gamma2 (p : ℝ) (S : Finset (Freq d)) (v w : Coeff d) (x : E d) :=
  (evalPair S (pairL p (carr p v w)) x - Gamma p S (L p v) w x - Gamma p S v (L p w) x)/2

theorem wave_sub (m n : Freq d) (x : E d) :
    wave (m-n) x = conj (wave n x) * wave m x := by
  simp only [wave,phase_sub,Complex.ofReal_sub,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add]
  congr 1
  ring

theorem eval_product (S : Finset (Freq d)) (v w : Coeff d) (x : E d) :
    evalPair S (prod v w) x = conj (evalPoly S v x) * evalPoly S w x := by
  simp only [evalPair,evalPoly,prod,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,wave_sub]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Gamma_def (p : ℝ) (S : Finset (Freq d)) (v w : Coeff d) (x : E d) :
    Gamma p S v w x = (evalPair S (pairL p (prod v w)) x -
      conj (evalPoly S (L p v) x) * evalPoly S w x -
      conj (evalPoly S v x) * evalPoly S (L p w) x)/2 := by
  rw [← eval_product,← eval_product]
  simp only [Gamma,evalPair,carr,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Gamma_mode (p : ℝ) (v w : Coeff d) (n m : Freq d) :
    carr p v w n m = K p n m * prod v w n m := by
  unfold carr pairL prod L eigen K
  rw [vec_sub,vec_sub,norm_sub_rev (vec m)]
  push_cast
  simp only [map_mul,map_neg,Complex.conj_ofReal]
  ring

theorem Gamma2_mode (p : ℝ) (v w : Coeff d) (n m : Freq d) :
    (pairL p (carr p v w) n m - carr p (L p v) w n m - carr p v (L p w) n m)/2 =
      (K p n m : ℂ)^2 * prod v w n m := by
  calc
    _ = (K p n m : ℂ) * carr p v w n m := by
      conv_lhs => rw [pairL,Gamma_mode,Gamma_mode,Gamma_mode]
      conv_rhs => unfold carr pairL
      ring
    _ = _ := by rw [Gamma_mode]; ring

def phased (v : Coeff d) (x : E d) : Coeff d := fun n => v n * wave n x

def formC (S : Finset (Freq d)) (M : Freq d → Freq d → ℝ) (v : Coeff d) :=
  ∑ n ∈ S, ∑ m ∈ S, prod v v n m * M n m

theorem gamma_forms (p : ℝ) (S : Finset (Freq d)) (v : Coeff d) (x : E d) :
    Gamma p S v v x = formC S (K p) (phased v x) ∧
    Gamma2 p S v v x = formC S (fun n m => K p n m ^ 2) (phased v x) := by
  constructor
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Gamma_mode,wave_sub]
    simp only [phased,prod,map_mul]
    ring
  simp only [Gamma2,Gamma,evalPair,formC,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul,← sub_mul,← div_mul_eq_mul_div,Gamma2_mode,wave_sub]
  simp only [Complex.ofReal_pow,phased,prod,map_mul]
  ring

theorem formC_eq (S : Finset (Freq d)) (M : Freq d → Freq d → ℝ) (v : Coeff d)
    (hs : ∀ i j, M i j = M j i) (h0 : ∀ i, M 0 i = 0) :
    formC S M v = (q (fun i j : ↥(S.erase 0) => M i.val j.val)
      (fun i => v i.val) : ℂ) := by
  have swap : conj (formC S M v) = formC S M v := by
    unfold formC
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [prod,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
    rw [hs j i]
    ring
  have e : formC S M v = formC (S.erase 0) M v := by
    unfold formC
    have er (f : Freq d → ℂ) (hf : f 0 = 0) : (∑ i ∈ S, f i) = ∑ i ∈ S.erase 0, f i := by
      symm
      refine Finset.sum_subset (Finset.erase_subset _ _) fun i hi nh => ?_
      by_cases a : i = 0
      · exact a ▸ hf
      exact (nh (Finset.mem_erase.mpr ⟨a,hi⟩)).elim
    refine (er _ (by simp [h0])).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact er _ (by simp [hs i 0,h0])
  apply Complex.ext
  · rw [e,Complex.ofReal_re]
    simp only [formC,q,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,prod,coeff]
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_attach]
    rfl
  have t := congrArg Complex.im swap
  rw [Complex.conj_im] at t
  rw [Complex.ofReal_im]
  linarith

open scoped ComplexOrder in
theorem pointwise (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hu : p < 2)
    (S : Finset (Freq d)) (v : Coeff d) (x : E d) :
    (bound d hd p : ℂ) * Gamma p S v v x ≤ Gamma2 p S v v x := by
  have h := (proposition_4_1 hd hp hu (S.erase 0) (Finset.notMem_erase _ _)).2.2
    (fun i => phased v x i.val)
  rw [(gamma_forms p S v x).1,(gamma_forms p S v x).2,
    formC_eq _ _ _ (Ksymm p) (fun i => (Kzero hp i).1),
    formC_eq _ _ _ (fun i j => by rw [Ksymm p i j]) (fun i => by simp [(Kzero hp i).1]),
    ← Complex.ofReal_mul]
  exact ⟨h.2,rfl⟩

#print axioms Gamma_def
#print axioms Gamma_mode
#print axioms Gamma2_mode
#print axioms pointwise
end
end FractionalCurvature.Signed
