import PersymmetricExtremals.Chains.Continuum.CompactEigenbasis

/-! The first, integral form of the transport nuclear bound.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Feature operator of a finite positive Borel measure. -/
def measureOperator (σ : Measure ℝ) : FeatureSpace →L[ℝ] FeatureSpace := ∫ x, featureProjection x ∂σ

/-- Integrability: `Integrable featureProjection σ`. -/
theorem featureProjection_integrable (σ : Measure ℝ) [IsFiniteMeasure σ] :
    Integrable featureProjection σ := by
  apply (integrable_const (μ := σ) (1 : ℝ)).mono' featureProjection_continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => (featureProjection_norm x).le)

/-- The identity `inner ℝ u (measureOperator σ v) = ∫ x, inner ℝ (feature x) u * inner ℝ (feature
x) v ∂σ`.
-/
theorem measureOperator_inner (σ : Measure ℝ) [IsFiniteMeasure σ] (u v : FeatureSpace) :
    inner ℝ u (measureOperator σ v) =
      ∫ x, inner ℝ (feature x) u * inner ℝ (feature x) v ∂σ := by
  rw [measureOperator, ContinuousLinearMap.integral_apply (featureProjection_integrable σ) v,
    ← integral_inner ((featureProjection_integrable σ).apply_continuousLinearMap v) u]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => featureProjection_inner x u v))

end
end PersymmetricExtremals.Chains.Continuum
