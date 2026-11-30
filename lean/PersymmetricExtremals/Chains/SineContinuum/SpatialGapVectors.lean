import PersymmetricExtremals.Chains.SineContinuum.SpatialGapBlockSpectrum
import PersymmetricExtremals.Chains.StringMeasure.BridgeHellingerCrossMoments

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum StringMeasure MeasureTheory Real
open scoped InnerProductSpace

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

/-- The canonical mode transported into the common dominating measure. -/
def spatialReferenceWeightedMode (j : ℕ) : BridgeL2 (spatialCommonMeasure θ) :=
  (canonicalBridgeSigma j)⁻¹ • spatialReferenceRootMap θ (canonicalBridgeCovarianceMode j)

theorem spatialReferenceWeightedMode_values {j : ℕ} (hj : 0<j) :
    spatialReferenceWeightedMode θ j =ᵐ[spatialCommonMeasure θ] fun s =>
      bridgeRootDensity canonicalBridgeMeasure (spatialCommonMeasure θ) s*canonicalBridgeModeValue j s := by
  let T := spatialReferenceRootMap θ
  let Ψ := canonicalBridgeCovarianceMode j
  let σ := canonicalBridgeSigma j
  have hT : T Ψ =ᵐ[spatialCommonMeasure θ] fun s =>
      bridgeRootDensity canonicalBridgeMeasure (spatialCommonMeasure θ) s*Ψ s :=
    bridgeRootSampling_values canonicalBridgeMeasure _ _ _
  filter_upwards [Lp.coeFn_smul σ⁻¹ (T Ψ),hT] with s hs hR
  change (σ⁻¹ • T Ψ : BridgeL2 (spatialCommonMeasure θ)) s = _
  rw [hs,Pi.smul_apply,smul_eq_mul,hR,canonicalBridgeCovarianceMode_value hj]
  have hσ : σ≠0 := (canonicalBridgeSigma_pos hj).ne'
  change σ⁻¹*(bridgeRootDensity canonicalBridgeMeasure (spatialCommonMeasure θ) s*
    (σ*canonicalBridgeModeValue j s))=_
  field_simp [hσ]

theorem spatialReferenceWeightedMode_adjoint {j : ℕ} (hj : 0<j) :
    (spatialReferenceRootMap θ).adjoint (spatialReferenceWeightedMode θ j) =
      canonicalBridgeSigma j • canonicalBridgeCovarianceMode j := by
  let σ := canonicalBridgeSigma j
  let Ψ := canonicalBridgeCovarianceMode j
  let V := spatialReferenceRootMap θ
  change V.adjoint (σ⁻¹ • V Ψ)=σ • Ψ
  rw [map_smul]
  change σ⁻¹ • (V.adjoint ∘L V) Ψ=σ • Ψ
  rw [spatialReferenceRootMap_covariance θ,canonicalBridgeCovarianceMode_eigen hj,smul_smul,
    ← canonicalBridgeSigma_sq hj]
  change (σ⁻¹*σ^2) • Ψ=σ • Ψ
  rw [pow_two,←mul_assoc,inv_mul_cancel₀ (show σ≠0 from (canonicalBridgeSigma_pos hj).ne'),one_mul]

theorem spatialReferenceWeightedMode_norm {j : ℕ} (hj : 0<j) : ‖spatialReferenceWeightedMode θ j‖=1 := by
  let σ := canonicalBridgeSigma j
  let Ψ := canonicalBridgeCovarianceMode j
  let V := spatialReferenceRootMap θ
  have hσ : 0<σ := canonicalBridgeSigma_pos hj
  have hSq : ‖V Ψ‖^2=σ^2 := by
    rw [← real_inner_self_eq_norm_sq,← ContinuousLinearMap.adjoint_inner_right]
    change ⟪Ψ,(V.adjoint ∘L V) Ψ⟫_ℝ=σ^2
    rw [spatialReferenceRootMap_covariance θ,canonicalBridgeCovarianceMode_eigen hj,
      real_inner_smul_right Ψ Ψ,real_inner_self_eq_norm_sq,canonicalBridgeCovarianceMode_norm hj,
      one_pow,mul_one,canonicalBridgeSigma_sq hj]
  have hV := (sq_eq_sq₀ (norm_nonneg _) hσ.le).mp hSq
  change ‖σ⁻¹ • V Ψ‖=1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 hσ.le),hV,inv_mul_cancel₀ hσ.ne']

/-- The unit test vector `2⁻¹ᐟ² (Ψ, v ρ₀)` of the gap inequality. -/
def spatialGapUnitVector (j : ℕ) : SpatialBlockSpace θ :=
  (sqrt 2)⁻¹ • WithLp.toLp 2 (canonicalBridgeCovarianceMode j,spatialReferenceWeightedMode θ j)

theorem spatialGapUnitVector_norm {j : ℕ} (hj : 0<j) : ‖spatialGapUnitVector θ j‖=1 := by
  let x : SpatialBlockSpace θ := WithLp.toLp 2 (canonicalBridgeCovarianceMode j,spatialReferenceWeightedMode θ j)
  have hx : ‖x‖^2=2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖canonicalBridgeCovarianceMode j‖^2+‖spatialReferenceWeightedMode θ j‖^2=2
    rw [canonicalBridgeCovarianceMode_norm hj,spatialReferenceWeightedMode_norm θ hj]
    norm_num
  have hNorm : ‖x‖=sqrt 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp (hx.trans (sq_sqrt (by norm_num)).symm)
  change ‖(sqrt 2)⁻¹ • x‖=1
  rw [norm_smul,Real.norm_of_nonneg (by positivity),hNorm,inv_mul_cancel₀ (sqrt_pos.2 (by norm_num)).ne']

theorem spatialGapMode_square_measurable (j : ℕ) : Measurable (fun p : UnitPoint => canonicalBridgeModeValue j p^2) := by
  have hW : Continuous bridgeWeight := by unfold bridgeWeight; fun_prop
  have hC : Continuous (canonicalBridgeModeValue j) :=
    (hW.const_mul _).mul (shifted j).derivative.continuous
  exact ((hC.comp continuous_subtype_val).pow 2).measurable

theorem spatialGapMode_square_bound {j : ℕ} (hj : 0<j) (p : UnitPoint) :
    ‖canonicalBridgeModeValue j p^2‖≤(canonicalBridgeSigma j)⁻¹^2 := by
  let v := canonicalBridgeModeValue j
  let σ := canonicalBridgeSigma j
  have hs : 0<σ := canonicalBridgeSigma_pos hj
  have h := norm_inner_le_norm (𝕜 := ℝ) (bridgeRepresenter p) (canonicalBridgeCovarianceMode j)
  rw [← bridgeSpace_apply,bridgeRepresenter_norm,canonicalBridgeCovarianceMode_norm hj,one_mul,
    canonicalBridgeCovarianceMode_value hj,norm_mul,Real.norm_of_nonneg hs.le] at h
  have hb : ‖v p‖≤σ⁻¹ := by
    rw [inv_eq_one_div,le_div_iff₀ hs,mul_comm]
    exact h
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

private theorem spatialGapMode_cross_inner {j : ℕ} (hj : 0<j) :
    ⟪spatialRootMap θ (canonicalBridgeCovarianceMode j),spatialReferenceWeightedMode θ j⟫_ℝ =
      canonicalBridgeSigma j * ∫ p : UnitPoint,
        canonicalBridgeModeValue j p^2*bridgeRootDensity θ canonicalBridgeMeasure p ∂canonicalBridgeMeasure := by
  let μ := spatialCommonMeasure θ
  let ρ := bridgeRootDensity θ μ
  let ρ₀ := bridgeRootDensity canonicalBridgeMeasure μ
  let v := canonicalBridgeModeValue j
  let σ := canonicalBridgeSigma j
  let Ψ := canonicalBridgeCovarianceMode j
  let A := spatialRootMap θ
  let U := spatialReferenceWeightedMode θ j
  have hA : A Ψ =ᵐ[μ] fun p => ρ p*Ψ p := bridgeRootSampling_values θ _ _ _
  have hAff := bridgeHellinger_cross_moment θ canonicalBridgeMeasure
    (spatialGapMode_square_measurable j) (spatialGapMode_square_bound hj)
  change (∫ p, v p^2*ρ p*ρ₀ p ∂μ)=_ at hAff
  rw [L2.inner_def,← hAff,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hA,spatialReferenceWeightedMode_values θ hj] with p hp hU
  change ⟪A Ψ p,U p⟫_ℝ = σ*(v p^2*ρ p*ρ₀ p)
  rw [hp,hU,canonicalBridgeCovarianceMode_value hj,Real.inner_apply]
  ring

theorem spatialGapBlock_expected_gap {j : ℕ} (hj : 0<j) :
    let σ := canonicalBridgeSigma j
    let z := spatialGapUnitVector θ j
    ⟪z,σ • z-spatialGapBlock θ z⟫_ℝ=σ*(1-∫ p : UnitPoint,
      canonicalBridgeModeValue j p^2*bridgeRootDensity θ canonicalBridgeMeasure p ∂canonicalBridgeMeasure) := by
  intro σ z
  let Ψ := canonicalBridgeCovarianceMode j
  let U := spatialReferenceWeightedMode θ j
  let A := spatialRootMap θ
  let a := (sqrt 2)⁻¹
  let w : SpatialBlockSpace θ := WithLp.toLp 2 (Ψ,U)
  have ha : a^2=1/2 := by
    unfold a
    rw [inv_pow,sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hz : ‖z‖=1 := spatialGapUnitVector_norm θ hj
  have hQ : ⟪z,spatialGapBlock θ z⟫_ℝ=⟪A Ψ,U⟫_ℝ := by
    change ⟪a • w,singularDilation A (a • w)⟫_ℝ = _
    rw [map_smul,real_inner_smul_left w (a • singularDilation A w) a,
      real_inner_smul_right w (singularDilation A w) a,singularDilation_apply,WithLp.prod_inner_apply]
    change a*(a*(⟪Ψ,A.adjoint U⟫_ℝ+⟪U,A Ψ⟫_ℝ))=⟪A Ψ,U⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm (A Ψ) U]
    rw [show a*(a*(⟪A Ψ,U⟫_ℝ+⟪A Ψ,U⟫_ℝ))=a^2*2*⟪A Ψ,U⟫_ℝ by ring,ha]
    norm_num
  rw [inner_sub_right,real_inner_smul_right z z σ,real_inner_self_eq_norm_sq,hz,one_pow,mul_one,hQ,
    spatialGapMode_cross_inner θ hj]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
