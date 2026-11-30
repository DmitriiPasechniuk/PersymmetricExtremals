import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalDefectAbel
import PersymmetricExtremals.Chains.SineContinuum.SpatialCanonicalKyFan
import PersymmetricExtremals.Chains.SineContinuum.SpatialLowModeBounds
import PersymmetricExtremals.Chains.SineContinuum.SpatialExactLinearization
import PersymmetricExtremals.Chains.SineContinuum.SpatialStabilityConstants
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory StringMeasure Continuum
open scoped Topology ENNReal InnerProductSpace
noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

theorem spatialStability_modeDefect_prefix_lower
    (hKyFan : ∀ j : ℕ,
      (∑ i ∈ Finset.range (j+1), ⟪canonicalBridgeCovarianceMode (i+1),
        bridgeCovariance θ (canonicalBridgeCovarianceMode (i+1))⟫_ℝ) ≤
      ∑ i ∈ Finset.range (j+1), (bridgeCovarianceData θ).eigenvalue i)
    (j : ℕ) :
    -(max (spatialDefectPrefix θ j) 0) ≤ spatialModeDefectPartial θ (j+1) := by
  have hMax := le_max_left (spatialDefectPrefix θ j) (0:ℝ)
  unfold spatialModeDefectPartial spatialDefectPrefix spatialModeDefect at *
  change (∑ i ∈ Finset.range (j+1), ((bridgeCovarianceData θ).eigenvalue i-canonicalBridgeLevel i)) ≤ _ at hMax
  change -max _ 0 ≤ ∑ i ∈ Finset.range (j+1),
    (canonicalBridgeLevel i-⟪canonicalBridgeCovarianceMode (i+1),
      bridgeCovariance θ (canonicalBridgeCovarianceMode (i+1))⟫_ℝ)
  simp only [Finset.sum_sub_distrib] at hMax ⊢
  linarith only [hMax,hKyFan j]

theorem spatialStability_defect_positive_part_bound (j : ℕ) :
    max (spatialDefectPrefix θ j) 0 ≤ 1 := by
  let D := bridgeCovarianceData θ
  have hT := (D.hasSum_trace_eigenvalues D.basis).unique
    (bridgeCovariance_hasSum_trace θ D.basis)
  have hS := D.eigenvalue_summable.sum_le_tsum (Finset.range (j+1)) (fun i _ => D.eigenvalue_nonneg i)
  rw [hT] at hS
  have hL : 0≤∑ i ∈ Finset.range (j+1), canonicalBridgeLevel i :=
    Finset.sum_nonneg fun i _ => (canonicalBridgeLevel_pos i).le
  unfold spatialDefectPrefix
  rw [max_le_iff,Finset.sum_sub_distrib]
  exact ⟨by linarith only [hS,hL],zero_le_one⟩

theorem spatialStability_delta_tail_hasSum
    (hSlopes : ∀ j ≥ 3, 0 < profileDelta j) :
    HasSum (fun k : ℕ => profileDelta (k+3)) (profileOmega 3) := by
  have h0 (k : ℕ) : 0 ≤ profileDelta (k+3) := (hSlopes _ (by omega)).le
  have hS (N : ℕ) :
      (∑ k ∈ Finset.range N, profileDelta (k+3))=profileOmega 3-profileOmega (N+3) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,ih,profileDelta]
      rw [show N+3+1=(N+1)+3 by omega]
      ring
  apply (hasSum_iff_tendsto_nat_of_nonneg h0 _).2
  have hω := (spatialNormal_profileOmega_tendsto spatialAbel_profileXi_tendsto_zero).comp
    (tendsto_add_atTop_nat 3)
  simpa only [hS,Function.comp_apply,sub_zero] using
    (tendsto_const_nhds (x:=profileOmega 3)).sub hω

theorem spatialStability_defect_tail_summable
    (hSlopes : ∀ j ≥ 3, 0 < profileDelta j) :
    Summable (spatialDefectSummand θ) := by
  apply Summable.of_nonneg_of_le _ _ (spatialStability_delta_tail_hasSum hSlopes).summable
  · intro j
    exact mul_nonneg (hSlopes _ (by omega)).le (le_max_right _ _)
  · intro j
    exact mul_le_of_le_one_right (hSlopes _ (by omega)).le (spatialStability_defect_positive_part_bound θ (j+2))

theorem spatialStability_abel_hasSum
    (hSlopes : ∀ j ≥ 3, 0 < profileDelta j) :
    HasSum (fun j => profileDelta (j+1)*spatialModeDefectPartial θ (j+1))
      ((∫ s, spatialNormal s ∂canonicalBridgeMeasure) - ∫ s, spatialNormal s ∂θ) := by
  let a (j : ℕ) := profileDelta (j+1)*spatialModeDefectPartial θ (j+1)
  have hB (j : ℕ) : ‖a (j+2)‖≤profileDelta (j+3) := by
    have ha : 0≤profileDelta (j+3) := (hSlopes _ (by omega)).le
    change ‖profileDelta (j+3)*spatialModeDefectPartial θ (j+3)‖≤_
    rw [norm_mul,Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_right ha
      (by simpa only [Real.norm_eq_abs] using spatialNormal_modeDefect_prefix_bound θ (j+3))
  have hA := (spatialStability_delta_tail_hasSum hSlopes).summable.of_norm_bounded hB
  have h := (summable_nat_add_iff 2).1 hA
  have he := tendsto_nhds_unique h.hasSum.tendsto_sum_nat (spatialNormal_defect_abel_tendsto θ)
  exact he ▸ h.hasSum

theorem spatialStability_defect_linear_lower
    (hSlopes : ∀ j ≥ 3, 0 < profileDelta j)
    (hTail : ∀ j : ℕ, -(max (spatialDefectPrefix θ j) 0) ≤ spatialModeDefectPartial θ (j+1)) :
    let H := bridgeHellinger θ canonicalBridgeMeasure
    (-(∑' k, spatialDefectSummand θ k)-2*spatialSigmaConstant*spatialSigmaGap θ-
      (6/25)*(∫ s : UnitPoint, bridgeWeight s ∂H) ≤
      (∫ s, spatialNormal s ∂canonicalBridgeMeasure)-(∫ s, spatialNormal s ∂θ)) := by
  let H := bridgeHellinger θ canonicalBridgeMeasure
  let a (j : ℕ) := profileDelta (j+1)*spatialModeDefectPartial θ (j+1)
  have ha : HasSum a ((∫ s, spatialNormal s ∂canonicalBridgeMeasure)-∫ s, spatialNormal s ∂θ) :=
    spatialStability_abel_hasSum θ hSlopes
  have hD := spatialStability_defect_tail_summable θ hSlopes
  have hAS := (summable_nat_add_iff 2).2 ha.summable
  have htail : -(∑' k, spatialDefectSummand θ k) ≤ ∑' k, a (k+2) := by
    rw [← tsum_neg]
    apply hD.neg.tsum_le_tsum _ hAS
    intro k
    have hN : 0≤profileDelta (k+3) := (hSlopes _ (by omega)).le
    have h := mul_le_mul_of_nonneg_left (hTail (k+2)) hN
    simpa only [spatialDefectSummand,a,mul_neg] using h
  have hHead := ha.summable.sum_add_tsum_nat_add 2
  rw [ha.tsum_eq] at hHead
  have hLow := spatialLowMode_abel_lower θ
  have hwInt : Integrable (fun s : UnitPoint => bridgeWeight s) H := by
    have hw : Continuous (fun s : UnitPoint => bridgeWeight s) := by unfold bridgeWeight; fun_prop
    apply (integrable_const (μ:=H) (1/2:ℝ)).mono' hw.aestronglyMeasurable
    exact ae_of_all _ fun s => by
      have hW : bridgeWeight s^2=(s:ℝ)*(1-(s:ℝ)) :=
        sq_sqrt (mul_nonneg s.property.1.le (sub_nonneg.mpr s.property.2.le))
      rw [Real.norm_of_nonneg (bridgeWeight_pos s.property).le]
      nlinarith only [hW,sq_nonneg ((s:ℝ)-1/2),bridgeWeight_pos s.property]
  have hP : (∫ p, spatialLowModePolynomial p ∂H) ≤ (6/25)*(∫ p : UnitPoint, bridgeWeight p ∂H) := by
    rw [← integral_const_mul]
    apply integral_mono (spatialLowMode_polynomial_integrable θ) (hwInt.const_mul _)
    intro p
    exact (spatialStability_low_mode_polynomial p).1.trans (spatialStability_low_mode_polynomial p).2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hHead
  change -2*spatialSigmaConstant*spatialSigmaGap θ-(∫ p, spatialLowModePolynomial p ∂H)≤a 0+a 1 at hLow
  dsimp only
  linarith only [hHead,hLow,hP,htail]

theorem spatialStability_of_spectral_comparison
    (hSlopes : ∀ j ≥ 3, 0 < profileDelta j)
    (hTail : ∀ j : ℕ, -(max (spatialDefectPrefix θ j) 0) ≤ spatialModeDefectPartial θ (j+1)) :
    let H := bridgeHellinger θ canonicalBridgeMeasure
    ENNReal.ofReal ((measureEnergy canonicalBridgeMeasure (1/4)).toReal+
        (1/20)*(∫ s : UnitPoint, bridgeWeight s ∂H)-spatialSpectralDefect θ) ≤
      measureEnergy θ (1/4) := by
  let H := bridgeHellinger θ canonicalBridgeMeasure
  have hE := spatialEnergy_linearization θ
  have hL := spatialStability_defect_linear_lower θ hSlopes hTail
  have hH := (spatialStability_hellinger_lower θ).2.2.trans <|
    (spatialStability_hellinger_lower θ).2.1.trans (spatialStability_hellinger_lower θ).1
  have hI : 0≤∫ s : UnitPoint, bridgeWeight s ∂H :=
    integral_nonneg fun s => (bridgeWeight_pos s.property).le
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hE
  unfold spatialSpectralDefect
  dsimp only at hL hH
  linarith only [hL,hH,hI]

theorem spatialStability_modeDefect_prefix_actual (j : ℕ) :
    -(max (spatialDefectPrefix θ j) 0) ≤ spatialModeDefectPartial θ (j+1) :=
  spatialStability_modeDefect_prefix_lower θ
    (fun n => canonicalBridge_prefix_quadratic_le θ (n+1)) j

theorem spatialStability_of_tail_slopes (hSlopes : ∀ j ≥ 3, 0 < profileDelta j) :
    let H := bridgeHellinger θ canonicalBridgeMeasure
    ENNReal.ofReal ((measureEnergy canonicalBridgeMeasure (1/4)).toReal+
        (1/20)*(∫ s : UnitPoint, bridgeWeight s ∂H)-spatialSpectralDefect θ) ≤
      measureEnergy θ (1/4) :=
  spatialStability_of_spectral_comparison θ hSlopes (spatialStability_modeDefect_prefix_actual θ)


end
end PersymmetricExtremals.Chains.SineContinuum
