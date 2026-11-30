import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeCovarianceModes
import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeLegendreSpectrum
import PersymmetricExtremals.Chains.StringMeasure.BridgeHellingerMoments

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum StringMeasure MeasureTheory Filter Real
open scoped InnerProductSpace ENNReal

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

/-- Zero based here, so index `i` compares the printed modes numbered `i + 1`. -/
def spatialSigmaDistance (i : ℕ) : ℝ :=
  |sqrt ((bridgeCovarianceData θ).eigenvalue i)-canonicalBridgeSigma (i+1)|

def spatialSigmaGap : ℝ :=
  max (spatialSigmaDistance θ 0) (max (spatialSigmaDistance θ 1) (spatialSigmaDistance θ 2))

def spatialModeDefect (j : ℕ) : ℝ :=
  (canonicalBridgeDegree j)⁻¹-⟪canonicalBridgeCovarianceMode j,
    bridgeCovariance θ (canonicalBridgeCovarianceMode j)⟫_ℝ

def spatialModeGapCoefficient (j : ℕ) : ℝ :=
  canonicalBridgeSigma j*((canonicalBridgeDegree 1)⁻¹+(canonicalBridgeDegree j)⁻¹)/
    (canonicalBridgeSigma j-canonicalBridgeSigma (j+1))-(canonicalBridgeDegree j)⁻¹

private theorem canonicalBridgeModeValue_continuous {j : ℕ} : Continuous (canonicalBridgeModeValue j) := by
  unfold canonicalBridgeModeValue
  have hw : Continuous bridgeWeight := by unfold bridgeWeight; fun_prop
  exact (hw.const_mul _).mul (shifted j).derivative.continuous

/-- Squaring the canonical pointwise representatives gives unit mass. -/
theorem canonicalBridgeMode_square_normalization {j : ℕ} (hj : 0<j) :
    (∫ s : UnitPoint, canonicalBridgeModeValue j s ^ 2 ∂canonicalBridgeMeasure)=1 := by
  calc
    _ = ‖canonicalBridgeLegendreMode j‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(canonicalBridgeMode_memLp j).coeFn_toLp] with s hs
      simp only [canonicalBridgeLegendreMode,hs,Real.inner_apply,pow_two]
    _ = 1 := by rw [canonicalBridgeLegendreMode_norm hj,one_pow]

theorem spatialModeMoment_eq {j : ℕ} (hj : 0<j) :
    ⟪canonicalBridgeCovarianceMode j,bridgeCovariance θ (canonicalBridgeCovarianceMode j)⟫_ℝ =
      (canonicalBridgeDegree j)⁻¹ * ∫ s : UnitPoint, canonicalBridgeModeValue j s ^ 2 ∂θ := by
  unfold bridgeCovariance
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,L2.inner_def,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [bridgeSampling_values θ (canonicalBridgeCovarianceMode j)] with s hs
  rw [hs,canonicalBridgeCovarianceMode_value hj,Real.inner_apply,← pow_two,mul_pow,
    canonicalBridgeSigma_sq hj]

/-- The exact Hellinger decomposition of the defect in each positive mode. -/
theorem spatialModeDefect_hellinger {j : ℕ} (hj : 0<j) :
    spatialModeDefect θ j = 2*(canonicalBridgeDegree j)⁻¹ *
      (1-∫ s : UnitPoint, canonicalBridgeModeValue j s ^ 2*bridgeRootDensity θ canonicalBridgeMeasure s
        ∂canonicalBridgeMeasure)-
      (canonicalBridgeDegree j)⁻¹ * ∫ s : UnitPoint, canonicalBridgeModeValue j s ^ 2
        ∂bridgeHellinger θ canonicalBridgeMeasure := by
  let v (s : UnitPoint) := canonicalBridgeModeValue j s
  let ν := canonicalBridgeMeasure
  have hv : Measurable (fun s : UnitPoint => v s^2) :=
    ((canonicalBridgeModeValue_continuous (j := j)).comp continuous_subtype_val).measurable.pow_const 2
  have hC (s : UnitPoint) : ‖v s^2‖ ≤ (canonicalBridgeSigma j)⁻¹^2 := by
    have hs := canonicalBridgeSigma_pos hj
    have h := norm_inner_le_norm (𝕜 := ℝ) (bridgeRepresenter s) (canonicalBridgeCovarianceMode j)
    rw [← bridgeSpace_apply,bridgeRepresenter_norm,canonicalBridgeCovarianceMode_norm hj,one_mul,
      canonicalBridgeCovarianceMode_value hj,norm_mul,Real.norm_of_nonneg hs.le] at h
    have hb : ‖v s‖ ≤ (canonicalBridgeSigma j)⁻¹ := by
      rw [inv_eq_one_div,le_div_iff₀ hs,mul_comm]
      exact h
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have h := bridgeHellinger_bounded_moment θ ν hv hC
  rw [canonicalBridgeMode_square_normalization hj] at h
  unfold spatialModeDefect
  rw [spatialModeMoment_eq θ hj]
  linear_combination ((canonicalBridgeDegree j)⁻¹)*h

/-- The three low singular values used in the gap bound. -/
theorem spatialMode_low_sigmas :
    (canonicalBridgeSigma 1)^2=1/2 ∧ (canonicalBridgeSigma 2)^2=1/6 ∧
      (canonicalBridgeSigma 3)^2=1/12 := by
  refine ⟨?_,?_,?_⟩ <;>
    rw [canonicalBridgeSigma_sq (by decide)] <;> norm_num [canonicalBridgeDegree]

private theorem spatialModeRatio {a b r : ℝ} (hb : 0<b) (h : a=r*b) :
    a/(a-b)=r/(r-1) := by
  rw [h,show r*b-b=(r-1)*b by ring]
  exact mul_div_mul_right _ _ hb.ne'

/-- Closed forms for the two coefficients in the gap inequality. -/
theorem spatialMode_gap_coefficients :
    spatialModeGapCoefficient 1=1+sqrt 3/2 ∧
    spatialModeGapCoefficient 2=(7+4*sqrt 2)/6 := by
  let σ₁ := canonicalBridgeSigma 1
  let σ₂ := canonicalBridgeSigma 2
  let σ₃ := canonicalBridgeSigma 3
  obtain ⟨h₁,h₂,h₃⟩ := spatialMode_low_sigmas
  have hP₁ : 0<σ₁ := canonicalBridgeSigma_pos (by decide)
  have hP₂ : 0<σ₂ := canonicalBridgeSigma_pos (by decide)
  have hP₃ : 0<σ₃ := canonicalBridgeSigma_pos (by decide)
  have hs₃ : (sqrt 3)^2 = 3 := sq_sqrt (by norm_num)
  have hs₂ : (sqrt 2)^2 = 2 := sq_sqrt (by norm_num)
  have ht₃ : 1<sqrt 3 := by nlinarith only [hs₃,sqrt_nonneg (3:ℝ)]
  have ht₂ : 1<sqrt 2 := by nlinarith only [hs₂,sqrt_nonneg (2:ℝ)]
  have hA : σ₁=sqrt 3*σ₂ := by
    apply (sq_eq_sq₀ hP₁.le (mul_nonneg (sqrt_nonneg _) hP₂.le)).1
    rw [mul_pow,hs₃,show σ₁^2=1/2 from h₁,show σ₂^2=1/6 from h₂]
    norm_num
  have hB : σ₂=sqrt 2*σ₃ := by
    apply (sq_eq_sq₀ hP₂.le (mul_nonneg (sqrt_nonneg _) hP₃.le)).1
    rw [mul_pow,hs₂,show σ₂^2=1/6 from h₂,show σ₃^2=1/12 from h₃]
    norm_num
  have hRatio₁ : sqrt 3/(sqrt 3-1)=(3+sqrt 3)/2 := by
    apply (div_eq_iff (sub_ne_zero.mpr ht₃.ne')).2
    nlinarith only [hs₃]
  have hRatio₂ : sqrt 2/(sqrt 2-1)=2+sqrt 2 := by
    apply (div_eq_iff (sub_ne_zero.mpr ht₂.ne')).2
    nlinarith only [hs₂]
  constructor
  · change σ₁*((canonicalBridgeDegree 1)⁻¹+(canonicalBridgeDegree 1)⁻¹)/(σ₁-σ₂)-
      (canonicalBridgeDegree 1)⁻¹=1+sqrt 3/2
    rw [mul_div_right_comm,spatialModeRatio hP₂ hA,hRatio₁]
    norm_num [canonicalBridgeDegree]
    ring
  · change σ₂*((canonicalBridgeDegree 1)⁻¹+(canonicalBridgeDegree 2)⁻¹)/(σ₂-σ₃)-
      (canonicalBridgeDegree 2)⁻¹=(7+4*sqrt 2)/6
    rw [mul_div_right_comm,spatialModeRatio hP₃ hB,hRatio₂]
    norm_num [canonicalBridgeDegree]
    ring

end
end PersymmetricExtremals.Chains.SineContinuum
