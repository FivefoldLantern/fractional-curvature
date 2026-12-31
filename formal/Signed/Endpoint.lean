import Curvature

namespace FractionalCurvature
noncomputable section
open Finset Filter Topology
set_option maxHeartbeats 3000000

theorem cutoff_antitone (p : ℝ) (h : 1 < p) (u : p < 2) :
    Antitone (finiteCurvature p) := by
  apply antitone_nat_of_succ_le
  intro n
  have ne : (values p (n+1)).Nonempty := by
    refine ⟨_, embed (x := fun _ => 1) ?_⟩
    exact fun e => one_ne_zero (congrFun e 0)
  exact le_csInf ne fun a ha => csInf_le ⟨_,values_bound h u _⟩ (next_cutoff p _ ha)

theorem gap_asymptotic :
    Tendsto (fun p => gap p / (2-p)) (𝓝[<] (2:ℝ)) (𝓝 (2*Real.log 2)) := by
  let g (p : ℝ) := (2:ℝ)^(p-1)
  have h : HasDerivAt g (2 * Real.log 2) 2 := by
    have a := HasDerivAt.const_rpow (a:=2) (by norm_num) ((hasDerivAt_id' (2:ℝ)).sub_const 1)
    norm_num [g,mul_comm] at a ⊢
    exact a
  have t := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsLT_le_nhdsNE _)
  convert t using 1
  funext p
  rw [slope_def_field]
  unfold gap g
  norm_num
  rw [← neg_div_neg_eq,neg_sub,neg_sub]

theorem rational_root :
    (19861849:ℝ)/10000000 < (2:ℝ)^((199:ℝ)/100-1) ∧
    (2:ℝ)^((199:ℝ)/100-1) < 19861850 / 10000000 := by
  let a := (2:ℝ)^((199:ℝ)/100-1)
  have h : a ^ 100 = (2:ℝ)^99 := by
    unfold a
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have p : 0 < a := by unfold a; positivity
  constructor
  · by_contra! g
    have e := pow_le_pow_left₀ p.le g 100
    rw [h] at e
    norm_num at e
  · by_contra! g
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19861850 / 10000000) g 100
    rw [h] at e
    norm_num at e

theorem bounds_199 :
    1381/100000 < curvature ((199:ℝ)/100) ∧ curvature ((199:ℝ)/100) < 5488/100000 := by
  obtain ⟨_,lo,hi⟩ := two_sided ((199:ℝ)/100) (by norm_num) (by norm_num)
  have a := hi.trans (min_le_right _ _)
  obtain ⟨b,c⟩ := rational_root
  have e : (2:ℝ)^((199:ℝ)/100) = 2*(2:ℝ)^((199:ℝ)/100-1) := by
    rw [Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
    ring
  unfold gap at lo a
  rw [e] at a
  exact ⟨by linarith, by nlinarith [sq_nonneg ((2:ℝ)^((199:ℝ)/100-1)-19861849/10000000)]⟩

#print axioms cutoff_antitone
#print axioms gap_asymptotic
#print axioms bounds_199
end
end FractionalCurvature
