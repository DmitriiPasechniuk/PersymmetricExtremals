import PersymmetricExtremals.Chains.StringMeasure.BridgeHellingerOperator
import PersymmetricExtremals.Chains.StringMeasure.StringBridgePositiveSpectrum

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum MeasureTheory
open scoped InnerProductSpace

noncomputable section

variable (θ μ : Measure UnitPoint) [IsProbabilityMeasure θ] [IsFiniteMeasure μ]

/-- The square-root density inclusion into the common measure preserves
  the covariance operator of the measure `θ`. -/
theorem bridgeRootSampling_covariance (hle : θ≤μ) :
    (bridgeRootSampling θ μ hle).adjoint ∘L bridgeRootSampling θ μ hle=bridgeCovariance θ := by
  let U := bridgeRootSampling θ μ hle
  let V := bridgeSampling θ
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℝ
  intro f
  change ⟪f,U.adjoint (U g)⟫_ℝ=⟪f,V.adjoint (V g)⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  calc
    _ = ∫ p, (θ.rnDeriv μ p).toReal*(f p*g p) ∂μ := by
      apply integral_congr_ae
      filter_upwards [bridgeRootSampling_values θ μ hle f,bridgeRootSampling_values θ μ hle g]
        with p hf hg
      change ⟪U f p,U g p⟫_ℝ = _
      rw [hf,hg,Real.inner_apply,← bridgeRootDensity_sq]
      ring
    _ = ∫ p, f p*g p ∂θ := integral_toReal_rnDeriv_mul hle.absolutelyContinuous
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [bridgeSampling_values θ f,bridgeSampling_values θ g] with p hf hg
      change f p*g p=⟪V f p,V g p⟫_ℝ
      rw [hf,hg,Real.inner_apply]

theorem bridgeRootSampling_isCompact (hle : θ≤μ) : IsCompactOperator (bridgeRootSampling θ μ hle) := by
  apply isCompact_of_adjoint_comp
  rw [bridgeRootSampling_covariance]
  exact bridgeCovariance_isCompact θ

end
end PersymmetricExtremals.Chains.StringMeasure
