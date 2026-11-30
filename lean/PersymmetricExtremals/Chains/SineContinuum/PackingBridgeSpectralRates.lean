import PersymmetricExtremals.Chains.SineContinuum.SpatialSpectralDefect
import PersymmetricExtremals.Chains.SineContinuum.SpatialGapScalar

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum StringMeasure MeasureTheory Real
noncomputable section

private theorem sqrt_difference_le {x y b : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hb : 0<b) (hyb : b≤sqrt y) : |sqrt x-sqrt y|≤|x-y|/b := by
  have hp : 0≤sqrt x+sqrt y := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hf : (sqrt x-sqrt y)*(sqrt x+sqrt y)=x-y := by
    nlinarith only [sq_sqrt hx,sq_sqrt hy]
  apply (le_div_iff₀ hb).2
  calc
    _ ≤ |sqrt x-sqrt y| *(sqrt x+sqrt y) :=
      mul_le_mul_of_nonneg_left (hyb.trans (le_add_of_nonneg_left (sqrt_nonneg _))) (abs_nonneg _)
    _ = _ := by rw [← abs_of_nonneg hp,← abs_mul,hf]

/-- The leading three squared eigenvalue errors control the corresponding
  square roots and the Hellinger coefficient. -/
theorem spatialPacking_gap_rates (θ : Measure UnitPoint) [IsProbabilityMeasure θ]
    {d : ℝ} (hd : ∀ i≤2, |(bridgeCovarianceData θ).eigenvalue i-canonicalBridgeLevel i|≤d) :
    spatialSigmaGap θ≤4*d ∧ max (spatialHellingerConstant θ-2) 0≤16*d := by
  have hd₀ : 0≤d := (abs_nonneg _).trans (hd 0 (by decide))
  have hs₃ : 1/4≤canonicalBridgeSigma 3 := by
    have hp : 0≤canonicalBridgeSigma 3 := (canonicalBridgeSigma_pos (by decide)).le
    rw [← sqrt_sq hp,spatialMode_low_sigmas.2.2]
    exact le_sqrt_of_sq_le (by norm_num)
  have hroot (i : ℕ) (hi : i≤2) : 1/4≤canonicalBridgeSigma (i+1) := by
    rcases hi.eq_or_lt with he|he
    · simpa only [he] using hs₃
    · exact hs₃.trans (canonicalBridgeSigma_strict_order he).le
  have hs (i : ℕ) (hi : i≤2) : spatialSigmaDistance θ i≤4*d := by
    have h := sqrt_difference_le ((bridgeCovarianceData θ).eigenvalue_nonneg i)
      (canonicalBridgeLevel_pos i).le (by norm_num : (0:ℝ)<1/4) (hroot i hi)
    exact h.trans ((div_le_div_of_nonneg_right (hd i hi) (by norm_num)).trans_eq (by ring))
  have hσ : spatialSigmaGap θ≤4*d := max_le (hs 0 (by decide)) (max_le (hs 1 (by decide)) (hs 2 (by decide)))
  let T := bridgeCovarianceData θ
  have hTsum : (∑' k, T.eigenvalue k)=1 := by
    rw [T.eigenvalue_tsum]
    have h := bridgeCovariance_hasSum_trace θ T.basis
    simpa only [T.diagonal_eq] using h.tsum_eq
  have hTtop : T.eigenvalue 0≤1 := by
    rw [← hTsum]
    simpa only [Finset.sum_singleton] using T.eigenvalue_summable.sum_le_tsum {0}
      (fun k _ => T.eigenvalue_nonneg k)
  let x := sqrt (T.eigenvalue 0)
  let y := sqrt (1/2:ℝ)
  have hx : x≤1 := by simpa only [sqrt_one] using sqrt_le_sqrt hTtop
  have hy : y≤1 := by simpa only [sqrt_one] using sqrt_le_sqrt (by norm_num : (1/2:ℝ)≤1)
  have hys : y^2=1/2 := sq_sqrt (by norm_num)
  have hdist : |x-y|≤4*d := by
    have hyy : canonicalBridgeSigma 1=y := by
      unfold canonicalBridgeSigma y
      congr 1
      norm_num [canonicalBridgeDegree]
    have h := hs 0 (by decide)
    change |x-canonicalBridgeSigma 1|≤4*d at h
    rwa [hyy] at h
  have hc₀ : spatialHellingerConstant θ-2=(x-y)*(x+3*y) := by
    rw [spatialHellingerConstant,← bridge_sorted_levels_eq θ 0,canonicalBridge_first_level]
    change (x+y)^2-2=(x-y)*(x+3*y)
    nlinarith only [hys]
  have hc : spatialHellingerConstant θ-2≤16*d := by
    rw [hc₀]
    calc
      _ ≤ |x-y| *(x+3*y) := mul_le_mul_of_nonneg_right (le_abs_self _)
        (add_nonneg (sqrt_nonneg _) (mul_nonneg (by norm_num) (sqrt_nonneg _)))
      _ ≤ (4*d)*4 := mul_le_mul hdist (by linarith only [hx,hy])
        (by unfold x y; positivity) (mul_nonneg (by norm_num) hd₀)
      _ = _ := by ring
  exact ⟨hσ,max_le hc (by positivity)⟩

end
end PersymmetricExtremals.Chains.SineContinuum
