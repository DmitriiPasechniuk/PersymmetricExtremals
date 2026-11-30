import PersymmetricExtremals.Chains.SineContinuum.FrobeniusEquation
import Mathlib.Analysis.Real.Pi.Bounds

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Polynomial

noncomputable section

theorem spatial_midpoint_partial :
    (∑ k ∈ Finset.range 5, (Nat.choose (2*k) k : ℝ)^2 / 2^(5*k)) = 308553/262144 :=
  by norm_num [Finset.sum_range_succ, Nat.choose]

/-- Five nonnegative terms of the hypergeometric power series suffice for
the rational bound used in the spatial comparison. -/
theorem spatial_midpoint_lower :
    (∑ k ∈ Finset.range 5, (Nat.choose (2*k) k : ℝ)^2 / 2^(5*k)) ≤
      hypergeometricF (1/2) := by
  have h : (∑ k ∈ Finset.range 5, regularCoefficient k*(1/2:ℝ)^k) = 308553/262144 := by
    norm_num [Finset.sum_range_succ, regularCoefficient, ascPochhammer_succ_eval]
  rw [spatial_midpoint_partial,← h,hypergeometricF_regular_series]
  have hs := series_summable regular_bound (p := (1/2:ℝ)) (by norm_num)
  exact hs.sum_le_tsum _ (fun n _ => mul_nonneg (regularCoefficient_nonneg n) (by positivity))

theorem spatial_midpoint_rational :
    49/5 < π^2 ∧
      7/6 < (49/80)*hypergeometricF (1/2)^4 ∧
      (49/80)*hypergeometricF (1/2)^4 ≤ (π^2/16)*hypergeometricF (1/2)^4 := by
  have hπ : 49/5 < π^2 := by
    nlinarith only [Real.pi_gt_d2, sq_nonneg (π-(3.14:ℝ))]
  have hf : (308553/262144:ℝ) ≤ hypergeometricF (1/2) := spatial_midpoint_partial ▸ spatial_midpoint_lower
  have hq : (308553/262144:ℝ)^4 ≤ hypergeometricF (1/2)^4 :=
    pow_le_pow_left₀ (by positivity) hf 4
  have hbound : (7/6:ℝ) < (49/80)*(308553/262144)^4 := by norm_num
  refine ⟨hπ,hbound.trans_le (mul_le_mul_of_nonneg_left hq (by norm_num)),?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end PersymmetricExtremals.Chains.SineContinuum
