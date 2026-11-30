import PersymmetricExtremals.Chains.SineContinuum.SpatialGapVectors
import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeTopLevel

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum StringMeasure MeasureTheory Real
open scoped InnerProductSpace ENNReal

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

/-- The difference of the two root densities times the same canonical mode. -/
def spatialModeDensityDifference (j : ℕ) : BridgeL2 (spatialCommonMeasure θ) :=
  (canonicalBridgeSigma j)⁻¹ • ((spatialReferenceRootMap θ-spatialRootMap θ) (canonicalBridgeCovarianceMode j))

theorem spatialModeDensityDifference_values {j : ℕ} (hj : 0<j) :
    spatialModeDensityDifference θ j =ᵐ[spatialCommonMeasure θ] fun p =>
      (bridgeRootDensity canonicalBridgeMeasure (spatialCommonMeasure θ) p-
        bridgeRootDensity θ (spatialCommonMeasure θ) p)*canonicalBridgeModeValue j p := by
  let μ := spatialCommonMeasure θ
  let σ := canonicalBridgeSigma j
  let Ψ := canonicalBridgeCovarianceMode j
  let V := spatialReferenceRootMap θ
  let A := spatialRootMap θ
  let X := V Ψ-A Ψ
  have hV : V Ψ =ᵐ[μ] fun p => bridgeRootDensity canonicalBridgeMeasure μ p*Ψ p :=
    bridgeRootSampling_values canonicalBridgeMeasure _ _ _
  have hA : A Ψ =ᵐ[μ] fun p => bridgeRootDensity θ μ p*Ψ p := bridgeRootSampling_values θ _ _ _
  filter_upwards [Lp.coeFn_smul σ⁻¹ X,Lp.coeFn_sub (V Ψ) (A Ψ),hV,hA] with p hp hX hv ha
  change (σ⁻¹ • X : BridgeL2 μ) p = _
  change X p = V Ψ p-A Ψ p at hX
  rw [hp,Pi.smul_apply,smul_eq_mul,hX,hv,ha,canonicalBridgeCovarianceMode_value hj]
  have hσ : σ≠0 := (canonicalBridgeSigma_pos hj).ne'
  change σ⁻¹*(bridgeRootDensity canonicalBridgeMeasure μ p*(σ*canonicalBridgeModeValue j p)-
    bridgeRootDensity θ μ p*(σ*canonicalBridgeModeValue j p))=_
  field_simp [hσ]
  ring

theorem spatialModeDensityDifference_norm_sq {j : ℕ} (hj : 0<j) :
    ‖spatialModeDensityDifference θ j‖^2 = ∫ p : UnitPoint,
      canonicalBridgeModeValue j p^2 ∂bridgeHellinger θ canonicalBridgeMeasure := by
  let μ := spatialCommonMeasure θ
  let d (p : UnitPoint) := ENNReal.ofReal ((bridgeRootDensity θ μ p-bridgeRootDensity canonicalBridgeMeasure μ p)^2)
  have hd : Measurable d := (((bridgeRootDensity_measurable θ μ).sub
    (bridgeRootDensity_measurable canonicalBridgeMeasure μ)).pow_const 2).ennreal_ofReal
  change _ = ∫ p : UnitPoint, canonicalBridgeModeValue j p^2 ∂μ.withDensity d
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,
    integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [spatialModeDensityDifference_values θ hj] with p hp
  rw [hp,Real.inner_apply,smul_eq_mul]
  unfold d
  rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  ring

private theorem spatialGapAdjointDifference {j : ℕ} (hj : 0<j) :
    (spatialReferenceRootMap θ-spatialRootMap θ).adjoint (spatialReferenceWeightedMode θ j) =
      (spatialReferenceRootMap θ).adjoint (spatialModeDensityDifference θ j) := by
  let μ := spatialCommonMeasure θ
  let V := spatialReferenceRootMap θ
  let A := spatialRootMap θ
  let U := spatialReferenceWeightedMode θ j
  let W := spatialModeDensityDifference θ j
  apply ext_inner_left ℝ
  intro g
  change ⟪g,(V-A).adjoint U⟫_ℝ=⟪g,V.adjoint W⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  have hV : V g =ᵐ[μ] fun p => bridgeRootDensity canonicalBridgeMeasure μ p*g p :=
    bridgeRootSampling_values canonicalBridgeMeasure _ _ _
  have hA : A g =ᵐ[μ] fun p => bridgeRootDensity θ μ p*g p := bridgeRootSampling_values θ _ _ _
  filter_upwards [Lp.coeFn_sub (V g) (A g),hV,hA,spatialReferenceWeightedMode_values θ hj,
    spatialModeDensityDifference_values θ hj] with p hsub hv ha hU hW
  change ⟪(V g-A g : BridgeL2 μ) p,U p⟫_ℝ=⟪V g p,W p⟫_ℝ
  change (V g-A g : BridgeL2 μ) p=V g p-A g p at hsub
  rw [hsub,hv,ha,hU,hW,Real.inner_apply,Real.inner_apply]
  ring

theorem spatialGapBlock_residual {j : ℕ} (hj : 0<j) :
    let σ := canonicalBridgeSigma j
    let z := spatialGapUnitVector θ j
    let W := spatialModeDensityDifference θ j
    σ • z-spatialGapBlock θ z = (sqrt 2)⁻¹ • WithLp.toLp 2
      ((spatialReferenceRootMap θ).adjoint W,σ • W) := by
  intro σ z W
  let V := spatialReferenceRootMap θ
  let A := spatialRootMap θ
  let Ψ := canonicalBridgeCovarianceMode j
  let U := spatialReferenceWeightedMode θ j
  let x : SpatialBlockSpace θ := WithLp.toLp 2 (Ψ,U)
  let c := (sqrt 2)⁻¹
  have hσ : σ≠0 := (canonicalBridgeSigma_pos hj).ne'
  have hFirst : σ • Ψ-A.adjoint U=V.adjoint W := by
    rw [← spatialReferenceWeightedMode_adjoint θ hj,← sub_apply,
      ← map_sub ContinuousLinearMap.adjoint]
    exact spatialGapAdjointDifference θ hj
  have hSecond : σ • U-A Ψ=σ • W := by
    change σ • (σ⁻¹ • V Ψ)-A Ψ=σ • (σ⁻¹ • (V Ψ-A Ψ))
    rw [smul_smul,smul_smul,mul_inv_cancel₀ hσ,one_smul,one_smul]
  change σ • (c • x)-singularDilation A (c • x)=_
  rw [map_smul,smul_comm σ c,← smul_sub c (σ • x) (singularDilation A x),singularDilation_apply]
  congr 1
  apply WithLp.ofLp_injective 2
  change (σ • Ψ-A.adjoint U,σ • U-A Ψ)=(V.adjoint W,σ • W)
  rw [hFirst,hSecond]

theorem spatialGapBlock_squared_residual {j : ℕ} (hj : 0<j) :
    let σ := canonicalBridgeSigma j
    let z := spatialGapUnitVector θ j
    let W := spatialModeDensityDifference θ j
    let I := ∫ p : UnitPoint, canonicalBridgeModeValue j p^2 ∂bridgeHellinger θ canonicalBridgeMeasure
    ‖σ • z-spatialGapBlock θ z‖^2=(1/2)*‖(spatialReferenceRootMap θ).adjoint W‖^2+
      (1/2)*(canonicalBridgeDegree j)⁻¹*I ∧
    ‖σ • z-spatialGapBlock θ z‖^2≤(1/2:ℝ)*(1/2+(canonicalBridgeDegree j)⁻¹)*I := by
  intro σ z W I
  let V := spatialReferenceRootMap θ
  have hEq : ‖W‖^2=I := spatialModeDensityDifference_norm_sq θ hj
  have hV : ‖V.adjoint‖^2=1/2 := by
    have hNorm : ‖V‖ = ‖bridgeSampling canonicalBridgeMeasure‖ :=
      bridgeRootSampling_opNorm canonicalBridgeMeasure _ _
    rw [LinearIsometryEquiv.norm_map,hNorm,bridgeSampling_opNorm_sq,
      bridgeIntegralOperator_norm_top,canonicalBridge_first_level]
  have hFirst : ‖V.adjoint W‖^2≤(1/2:ℝ)*I := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (V.adjoint.le_opNorm W) 2
    rwa [mul_pow,hV,hEq] at h
  have hσ : 0≤σ := (canonicalBridgeSigma_pos hj).le
  have hS : σ^2=(canonicalBridgeDegree j)⁻¹ := canonicalBridgeSigma_sq hj
  have hDef : ‖σ • z-spatialGapBlock θ z‖^2 = (1/2)*‖V.adjoint W‖^2+(1/2)*(canonicalBridgeDegree j)⁻¹*I := by
    let w : SpatialBlockSpace θ := WithLp.toLp 2 (V.adjoint W,σ • W)
    let c := (sqrt (2:ℝ))⁻¹
    have hr : σ • z-spatialGapBlock θ z = c • w := spatialGapBlock_residual θ hj
    have hc : 0≤c := inv_nonneg.2 (sqrt_nonneg _)
    have hC : c^2=1/2 := by
      unfold c
      rw [inv_pow,sq_sqrt (by norm_num : (0:ℝ)≤2)]
      norm_num
    have hPair : ‖w‖^2=‖V.adjoint W‖^2+‖σ • W‖^2 := WithLp.prod_norm_sq_eq_of_L2 w
    have hWeighted : ‖σ • W‖^2 = (canonicalBridgeDegree j)⁻¹*I := by
      rw [norm_smul σ W,Real.norm_of_nonneg hσ,mul_pow,hS,hEq]
    calc
      _ = ‖c • w‖^2 := congrArg (fun x : SpatialBlockSpace θ => ‖x‖^2) hr
      _ = (1/2)*(‖V.adjoint W‖^2+(canonicalBridgeDegree j)⁻¹*I) := by
        rw [norm_smul c w,Real.norm_of_nonneg hc,mul_pow,hC,hPair,hWeighted]
      _ = _ := by ring
  exact ⟨hDef,by rw [hDef]; linarith only [hFirst]⟩

end
end PersymmetricExtremals.Chains.SineContinuum
