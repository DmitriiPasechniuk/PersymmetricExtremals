import PersymmetricExtremals.Chains.SineContinuum.SpatialGapResidual
import PersymmetricExtremals.Chains.SineContinuum.SpatialGapScalar
import PersymmetricExtremals.Chains.Continuum.SpectralGapQuadratic

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum StringMeasure MeasureTheory Real
open scoped InnerProductSpace

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

theorem spatialGap_expected_bound {i : ℕ} (hi : i≤1) :
    let σ := canonicalBridgeSigma (i+1)
    let s := σ-canonicalBridgeSigma (i+2)
    let f (p : UnitPoint) := canonicalBridgeModeValue (i+1) p^2
    let I := ∫ p, f p ∂bridgeHellinger θ canonicalBridgeMeasure
    σ*(1-∫ p, f p*bridgeRootDensity θ canonicalBridgeMeasure p ∂canonicalBridgeMeasure)≤
      (1/2+(canonicalBridgeDegree (i+1))⁻¹)*I/(2*s)+spatialSigmaGap θ := by
  intro σ s f I
  let z := spatialGapUnitVector θ (i+1)
  let Q := spatialGapBlock θ
  have hj : 0 < i+1 := Nat.succ_pos i
  have hs : 0<s := sub_pos.2 (canonicalBridgeSigma_strict_order (Nat.lt_succ_self i))
  have hz : ‖z‖=1 := spatialGapUnitVector_norm θ hj
  have hSpec (t : ℝ) (ht : t∈spectrum ℝ Q) : σ-t≤(σ-t)^2/s+spatialSigmaGap θ :=
    spatialGap_signed_levels θ hi t ((spatialGapBlock_spectrum θ t).1 ht)
  have hC := spectral_gap_quadratic Q (spatialGapBlock_compact θ) (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (spatialGapBlock_selfAdjoint θ)) hSpec z hz
  have hR : ‖σ • z-Q z‖^2≤(1/2:ℝ)*(1/2+(canonicalBridgeDegree (i+1))⁻¹)*I :=
    (spatialGapBlock_squared_residual θ hj).2
  have h := hC.trans (add_le_add (div_le_div_of_nonneg_right hR hs.le) (le_refl (spatialSigmaGap θ)))
  have hExpect : ⟪z,σ • z-Q z⟫_ℝ=σ*(1-∫ p, f p*bridgeRootDensity θ canonicalBridgeMeasure p ∂canonicalBridgeMeasure) :=
    spatialGapBlock_expected_gap θ hj
  rw [hExpect] at h
  rw [← div_div]
  convert h using 1
  ring

theorem spatialGap_mode_bound {i : ℕ} (hi : i≤1) :
    spatialModeDefect θ (i+1)≤spatialModeGapCoefficient (i+1)*
      (∫ p : UnitPoint, canonicalBridgeModeValue (i+1) p^2 ∂bridgeHellinger θ canonicalBridgeMeasure)+
      2*canonicalBridgeSigma (i+1)*spatialSigmaGap θ := by
  let j := i+1
  let σ := canonicalBridgeSigma j
  let s := σ-canonicalBridgeSigma (j+1)
  let ell := (canonicalBridgeDegree j)⁻¹
  let I := ∫ p : UnitPoint, canonicalBridgeModeValue j p^2 ∂bridgeHellinger θ canonicalBridgeMeasure
  let K := 1-∫ p : UnitPoint, canonicalBridgeModeValue j p^2*
    bridgeRootDensity θ canonicalBridgeMeasure p ∂canonicalBridgeMeasure
  have hj : 0<j := Nat.succ_pos i
  have hσ : 0<σ := canonicalBridgeSigma_pos hj
  have he : σ^2=ell := canonicalBridgeSigma_sq hj
  have hE : spatialModeDefect θ j=2*ell*K-ell*I := spatialModeDefect_hellinger θ hj
  have hG : σ*K≤(1/2+ell)*I/(2*s)+spatialSigmaGap θ := spatialGap_expected_bound θ hi
  have hMul := mul_le_mul_of_nonneg_left hG (show 0≤2*σ by positivity)
  change spatialModeDefect θ j≤spatialModeGapCoefficient j*I+2*σ*spatialSigmaGap θ
  calc
    _ = (2*σ)*(σ*K)-ell*I := by rw [hE,← he]; ring
    _ ≤ (2*σ)*((1/2+ell)*I/(2*s)+spatialSigmaGap θ)-ell*I := sub_le_sub_right hMul _
    _ = _ := by
      have hC : spatialModeGapCoefficient j = σ*(1/2+ell)/s-ell := by
        unfold spatialModeGapCoefficient
        have hTop : (canonicalBridgeDegree 1)⁻¹=1/2 := by norm_num [canonicalBridgeDegree]
        rw [hTop]
      rw [hC]
      rw [← div_div]
      ring

end
end PersymmetricExtremals.Chains.SineContinuum
