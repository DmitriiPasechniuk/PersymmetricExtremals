import PersymmetricExtremals.Chains.SineContinuum.PeriodRoundedValues
import PersymmetricExtremals.Chains.SineContinuum.SpatialGapInequality
import PersymmetricExtremals.Chains.SineContinuum.SpatialGapScalar
import PersymmetricExtremals.Chains.SineContinuum.SpatialSpectralDefect
import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeFirstSquares

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory StringMeasure
open scoped InnerProductSpace
noncomputable section

theorem spatialLowMode_slope_bounds :
    (0 < profileOmega 3-profileOmega 1 ∧ profileOmega 3-profileOmega 1 ≤ 21/500) ∧
    (0 < profileOmega 3-profileOmega 2 ∧ profileOmega 3-profileOmega 2 ≤ 1/250) := by
  have h := profileOmega_first_bounds
  exact ⟨⟨by linarith only [h.1.1,h.2.1],by linarith only [h.1.2,h.2.2]⟩,
    ⟨by linarith only [h.2.1],h.2.2.le⟩⟩

theorem spatialLowMode_gap_coefficient_bounds :
    spatialModeGapCoefficient 1 < 15/8 ∧ spatialModeGapCoefficient 2 < 19/9 := by
  have h₁ : sqrt 3 < 7/4 :=
    (sqrt_lt' (by norm_num : (0:ℝ)<7/4)).2 (by norm_num)
  have h₂ : sqrt 2 < 17/12 :=
    (sqrt_lt' (by norm_num : (0:ℝ)<17/12)).2 (by norm_num)
  have h := spatialMode_gap_coefficients
  rw [h.1,h.2]
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

private theorem spatialLowMode_square_integrable {j : ℕ} (hj : 0 < j)
    (θ : Measure UnitPoint) [IsProbabilityMeasure θ] :
    Integrable (fun p : UnitPoint => canonicalBridgeModeValue j p^2)
      (bridgeHellinger θ canonicalBridgeMeasure) := by
  have hwR : Continuous bridgeWeight := by unfold bridgeWeight; fun_prop
  have hw : Continuous (fun s : UnitPoint => bridgeWeight s) := hwR.comp continuous_subtype_val
  have hl : Continuous (fun s : UnitPoint => (shifted j).derivative.eval (s:ℝ)) :=
    (shifted j).derivative.continuous.comp continuous_subtype_val
  have hM : Continuous (fun p : UnitPoint => canonicalBridgeModeValue j p^2) := by
    unfold canonicalBridgeModeValue
    exact (((hw.const_mul _).mul hl).pow 2)
  let σ := canonicalBridgeSigma j
  have hσ : 0 < σ := canonicalBridgeSigma_pos hj
  refine (integrable_const (σ⁻¹^2 : ℝ)).mono' hM.aestronglyMeasurable ?_
  exact ae_of_all _ fun p => by
    have h := norm_inner_le_norm (𝕜:=ℝ) (bridgeRepresenter p) (canonicalBridgeCovarianceMode j)
    rw [← bridgeSpace_apply,bridgeRepresenter_norm,canonicalBridgeCovarianceMode_norm hj,
      one_mul,canonicalBridgeCovarianceMode_value hj,norm_mul,Real.norm_of_nonneg hσ.le] at h
    have hx : ‖canonicalBridgeModeValue j p‖ ≤ σ⁻¹ := by
      rw [inv_eq_one_div,le_div_iff₀ hσ,mul_comm]
      exact h
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2

def spatialLowModePolynomial (p : UnitPoint) : ℝ :=
  let w := bridgeWeight p
  (21/500:ℝ)*(15/8)*6*w^2+(1/250:ℝ)*(19/9)*30*w^2*(1-4*w^2)

theorem spatialLowMode_polynomial_integrable (θ : Measure UnitPoint) [IsProbabilityMeasure θ] :
    Integrable spatialLowModePolynomial (bridgeHellinger θ canonicalBridgeMeasure) := by
  have hI₁ := spatialLowMode_square_integrable (j:=1) (by decide) θ
  have hI₂ := spatialLowMode_square_integrable (j:=2) (by decide) θ
  apply ((hI₁.const_mul ((21/500:ℝ)*(15/8))).add (hI₂.const_mul ((1/250:ℝ)*(19/9)))).congr
  exact ae_of_all _ fun p => by
    have h := canonicalBridge_first_two_squares p
    dsimp only [spatialLowModePolynomial,Pi.add_apply]
    rw [h.1,h.2]
    ring

theorem spatialLowMode_abel_first_two (θ : Measure UnitPoint) [IsProbabilityMeasure θ] :
    let E (j : ℕ) := ∑ i ∈ Finset.range j, spatialModeDefect θ (i+1)
    profileDelta 1*E 1+profileDelta 2*E 2 =
      -(profileOmega 3-profileOmega 1)*spatialModeDefect θ 1-
      (profileOmega 3-profileOmega 2)*spatialModeDefect θ 2 := by
  simp only [profileDelta,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  ring

theorem spatialLowMode_abel_lower (θ : Measure UnitPoint) [IsProbabilityMeasure θ] :
    let E (j : ℕ) := ∑ i ∈ Finset.range j, spatialModeDefect θ (i+1)
    (-2*spatialSigmaConstant*spatialSigmaGap θ-
      (∫ p : UnitPoint, spatialLowModePolynomial p ∂bridgeHellinger θ canonicalBridgeMeasure) ≤
      profileDelta 1*E 1+profileDelta 2*E 2) := by
  dsimp only
  let ν := canonicalBridgeMeasure
  let H := bridgeHellinger θ ν
  let ε := spatialSigmaGap θ
  let a := profileOmega 3-profileOmega 1
  let b := profileOmega 3-profileOmega 2
  let σ₁ := canonicalBridgeSigma 1
  let σ₂ := canonicalBridgeSigma 2
  let I₁ := ∫ p : UnitPoint, canonicalBridgeModeValue 1 p^2 ∂H
  let I₂ := ∫ p : UnitPoint, canonicalBridgeModeValue 2 p^2 ∂H
  have hε : 0≤ε := spatialSigmaGap_nonneg θ
  have ha : 0<a ∧ a≤21/500 := spatialLowMode_slope_bounds.1
  have hb : 0<b ∧ b≤1/250 := spatialLowMode_slope_bounds.2
  have hσ₁ : 0<σ₁ := canonicalBridgeSigma_pos (by decide)
  have hσ₂ : 0<σ₂ := canonicalBridgeSigma_pos (by decide)
  have hI₁ : 0≤I₁ := integral_nonneg fun _ => sq_nonneg _
  have hI₂ : 0≤I₂ := integral_nonneg fun _ => sq_nonneg _
  have h₁ : spatialModeDefect θ 1 ≤ (15/8)*I₁+2*σ₁*ε :=
    (spatialGap_mode_bound θ (i:=0) (by decide)).trans
      (add_le_add (mul_le_mul_of_nonneg_right spatialLowMode_gap_coefficient_bounds.1.le hI₁) le_rfl)
  have h₂ : spatialModeDefect θ 2 ≤ (19/9)*I₂+2*σ₂*ε :=
    (spatialGap_mode_bound θ (i:=1) (by decide)).trans
      (add_le_add (mul_le_mul_of_nonneg_right spatialLowMode_gap_coefficient_bounds.2.le hI₂) le_rfl)
  have hP₁ : a*spatialModeDefect θ 1 ≤ (21/500)*((15/8)*I₁+2*σ₁*ε) :=
    (mul_le_mul_of_nonneg_left h₁ ha.1.le).trans (mul_le_mul_of_nonneg_right ha.2 (by positivity))
  have hP₂ : b*spatialModeDefect θ 2 ≤ (1/250)*((19/9)*I₂+2*σ₂*ε) :=
    (mul_le_mul_of_nonneg_left h₂ hb.1.le).trans (mul_le_mul_of_nonneg_right hb.2 (by positivity))
  have hI : (∫ p : UnitPoint, spatialLowModePolynomial p ∂H) =
      ((21/500)*(15/8))*I₁+((1/250)*(19/9))*I₂ := by
    let P (p : UnitPoint) := ((21/500:ℝ)*(15/8))*canonicalBridgeModeValue 1 p^2+
      ((1/250:ℝ)*(19/9))*canonicalBridgeModeValue 2 p^2
    have he : (∫ p, spatialLowModePolynomial p ∂H) = ∫ p, P p ∂H := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        have h := canonicalBridge_first_two_squares p
        dsimp only [spatialLowModePolynomial,P]
        rw [h.1,h.2]
        ring
    rw [he]
    dsimp only [P,I₁,I₂]
    rw [integral_add ((spatialLowMode_square_integrable (j:=1) (by decide) θ).const_mul _)
      ((spatialLowMode_square_integrable (j:=2) (by decide) θ).const_mul _),
      integral_const_mul,integral_const_mul]
  rw [spatialLowMode_abel_first_two θ]
  change -2*spatialSigmaConstant*ε-(∫ p : UnitPoint, spatialLowModePolynomial p ∂H) ≤
    -a*spatialModeDefect θ 1-b*spatialModeDefect θ 2
  rw [hI]
  change -2*((21/500)*σ₁+(1/250)*σ₂)*ε-
    (((21/500)*(15/8))*I₁+((1/250)*(19/9))*I₂) ≤ -a*spatialModeDefect θ 1-b*spatialModeDefect θ 2
  nlinarith only [hP₁,hP₂]

end
end PersymmetricExtremals.Chains.SineContinuum
