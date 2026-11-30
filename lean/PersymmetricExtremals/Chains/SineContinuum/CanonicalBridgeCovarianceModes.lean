import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeLegendreNorm
import PersymmetricExtremals.Chains.StringMeasure.CutResidualVariational

namespace PersymmetricExtremals.Chains.SineContinuum

open StringMeasure MeasureTheory Filter Real
open scoped InnerProductSpace

noncomputable section

def canonicalBridgeSigma (j : ℕ) : ℝ :=
  sqrt (canonicalBridgeDegree j)⁻¹

def canonicalBridgeCovarianceMode (j : ℕ) : bridgeSpace :=
  (canonicalBridgeSigma j)⁻¹ •
    (bridgeSampling canonicalBridgeMeasure).adjoint (canonicalBridgeLegendreMode j)

theorem canonicalBridgeSigma_pos {j : ℕ} (hj : 0<j) : 0<canonicalBridgeSigma j :=
  sqrt_pos.2 (inv_pos.2 (canonicalBridgeDegree_pos hj))

theorem canonicalBridgeSigma_sq {j : ℕ} (hj : 0<j) :
    (canonicalBridgeSigma j)^2 = (canonicalBridgeDegree j)⁻¹ :=
  sq_sqrt (inv_pos.2 (canonicalBridgeDegree_pos hj)).le

theorem canonicalBridgeCovarianceMode_eigen {j : ℕ} (hj : 0<j) :
    bridgeCovariance canonicalBridgeMeasure (canonicalBridgeCovarianceMode j) =
      (canonicalBridgeDegree j)⁻¹ • canonicalBridgeCovarianceMode j := by
  let θ := canonicalBridgeMeasure
  let V := bridgeSampling θ
  let v := canonicalBridgeLegendreMode j
  let c := (canonicalBridgeSigma j)⁻¹
  let d := (canonicalBridgeDegree j)⁻¹
  change bridgeCovariance θ (c • V.adjoint v) = d • (c • V.adjoint v)
  rw [map_smul]
  change c • V.adjoint (bridgeIntegralOperator θ v) = d • (c • V.adjoint v)
  rw [canonicalBridgeLegendreMode_eigen hj,map_smul,smul_smul,smul_smul,mul_comm c d]

theorem canonicalBridgeCovarianceMode_norm {j : ℕ} (hj : 0<j) :
    ‖canonicalBridgeCovarianceMode j‖ = 1 := by
  let θ := canonicalBridgeMeasure
  let V := bridgeSampling θ
  let v := canonicalBridgeLegendreMode j
  let σ := canonicalBridgeSigma j
  let d := (canonicalBridgeDegree j)⁻¹
  have hQ : ‖V.adjoint v‖^2 = d := by
    rw [← real_inner_self_eq_norm_sq,ContinuousLinearMap.adjoint_inner_left]
    change ⟪v,bridgeIntegralOperator θ v⟫_ℝ = d
    rw [canonicalBridgeLegendreMode_eigen hj,real_inner_smul_right,real_inner_self_eq_norm_sq,
      canonicalBridgeLegendreMode_norm hj,one_pow,mul_one]
  have hS : 0 < σ := canonicalBridgeSigma_pos hj
  have hNorm : ‖V.adjoint v‖ = σ := by
    apply (sq_eq_sq₀ (norm_nonneg _) hS.le).1
    rw [hQ,canonicalBridgeSigma_sq hj]
  change ‖σ⁻¹ • V.adjoint v‖ = 1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 hS.le),hNorm,inv_mul_cancel₀ hS.ne']

theorem canonicalBridgeCovarianceMode_value {j : ℕ} (hj : 0<j) (s : UnitPoint) :
    canonicalBridgeCovarianceMode j s =
      canonicalBridgeSigma j*canonicalBridgeModeValue j s := by
  let θ := canonicalBridgeMeasure
  let V := bridgeSampling θ
  let v := canonicalBridgeLegendreMode j
  let σ := canonicalBridgeSigma j
  let d := (canonicalBridgeDegree j)⁻¹
  have hEval : (V.adjoint v : bridgeSpace) s = d*canonicalBridgeModeValue j s := by
    rw [bridgeSpace_apply,ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
    have hI : (∫ t : UnitPoint, ⟪V (bridgeRepresenter s) t,v t⟫_ℝ ∂θ) =
        ∫ t : UnitPoint, bridgeKernel s t*canonicalBridgeModeValue j t ∂θ := by
      apply integral_congr_ae
      filter_upwards [bridgeSampling_values θ (bridgeRepresenter s),(canonicalBridgeMode_memLp j).coeFn_toLp]
        with t ht hv
      change V (bridgeRepresenter s) t = (bridgeRepresenter s : bridgeSpace) t at ht
      change v t = canonicalBridgeModeValue j t at hv
      rw [ht,hv,bridgeSpace_apply,bridgeRepresenter_inner,Real.inner_apply]
      congr 1
      unfold bridgeKernel
      rw [min_comm (t:ℝ) (s:ℝ),mul_comm (t:ℝ) (s:ℝ),mul_comm (bridgeWeight t) (bridgeWeight s)]
    rw [hI,canonicalBridgeModeValue_integral hj]
  have hs : 0 < σ := canonicalBridgeSigma_pos hj
  have hSig : σ^2 = d := canonicalBridgeSigma_sq hj
  change (σ⁻¹ • V.adjoint v : bridgeSpace) s = _
  calc
    _ = σ⁻¹*((V.adjoint v : bridgeSpace) s) :=
      congrFun (RKHS.coe_smul (X := UnitPoint) (V := ℝ) (V.adjoint v) (σ⁻¹)) s
    _ = σ*canonicalBridgeModeValue j s := by
      rw [hEval,← hSig]
      field_simp [hs.ne']

end
end PersymmetricExtremals.Chains.SineContinuum
