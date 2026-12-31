import Signed.Enclosure
import Signed.Check150
import Signed.Check180
import Signed.Check199

/-! Exact intervals at the half unit of the last printed decimal.
The cutoff parameter 299 denotes the first 300 positive frequencies. -/
namespace FractionalCurvature.Arith
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem cutoff_150 :
    (179861:ℝ)/200000 ≤ finiteCurvature ((150:ℝ)/100) 299 ∧
    finiteCurvature ((150:ℝ)/100) 299 < 179863/200000 := by
  have e := enclosed (by norm_num [order]) (by norm_num [order]) (by decide) (by decide)
    C150.exact_powers (by decide +kernel) C150.upper_check C150.lower_check
  rw [show level C150.lo = (179861:ℝ)/200000 by norm_num [level,scale,D,C150.lo],
    show level C150.hi = (179863:ℝ)/200000 by norm_num [level,scale,D,C150.hi]] at e
  simpa only [order,Nat.cast_ofNat] using e

#print axioms cutoff_150

theorem cutoff_180 :
    (118709:ℝ)/200000 ≤ finiteCurvature ((180:ℝ)/100) 299 ∧
    finiteCurvature ((180:ℝ)/100) 299 < 118711/200000 := by
  have e := enclosed (by norm_num [order]) (by norm_num [order]) (by decide) (by decide)
    C180.exact_powers (by decide +kernel) C180.upper_check C180.lower_check
  rw [show level C180.lo = (118709:ℝ)/200000 by norm_num [level,scale,D,C180.lo],
    show level C180.hi = (118711:ℝ)/200000 by norm_num [level,scale,D,C180.hi]] at e
  simpa only [order,Nat.cast_ofNat] using e

#print axioms cutoff_180

theorem cutoff_199 :
    (9203:ℝ)/200000 ≤ finiteCurvature ((199:ℝ)/100) 299 ∧
    finiteCurvature ((199:ℝ)/100) 299 < 9205/200000 := by
  have e := enclosed (by norm_num [order]) (by norm_num [order]) (by decide) (by decide)
    C199.exact_powers (by decide +kernel) C199.upper_check C199.lower_check
  rw [show level C199.lo = (9203:ℝ)/200000 by norm_num [level,scale,D,C199.lo],
    show level C199.hi = (9205:ℝ)/200000 by norm_num [level,scale,D,C199.hi]] at e
  simpa only [order,Nat.cast_ofNat] using e

#print axioms cutoff_199

end
end FractionalCurvature.Arith
