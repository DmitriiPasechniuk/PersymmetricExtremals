import PersymmetricExtremals.Chains.Continuum.ExponentialFeature
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Feature Operator.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- Continuity: `Continuous featureProjection`. -/
theorem featureProjection_continuous : Continuous featureProjection := by
  unfold featureProjection
  exact ((InnerProductSpace.rankOne ℝ (E := FeatureSpace) (F := FeatureSpace)).continuous.comp
    feature_continuous).clm_apply feature_continuous

/-- The identity `inner ℝ u (featureProjection x v) = inner ℝ (feature x) u * inner ℝ (feature x)
v`.
-/
theorem featureProjection_inner (x : ℝ) (u v : FeatureSpace) :
    inner ℝ u (featureProjection x v) = inner ℝ (feature x) u * inner ℝ (feature x) v := by simp [featureProjection, real_inner_smul_right, real_inner_comm, mul_comm]

/-- The kernel operator of the density `m`: the Bochner integral of `m x` times the rank-one
operator of the feature at `x`.
-/
def densityOperator (m : ℝ → ℝ) : FeatureSpace →L[ℝ] FeatureSpace :=
  ∫ x, m x • featureProjection x

/-- Integrability: `Integrable (fun x => m x • featureProjection x)`. -/
theorem densityOperator_integrable {m : ℝ → ℝ} (hm : Integrable m) :
    Integrable (fun x => m x • featureProjection x) := by
  apply hm.norm.mono'
  · exact hm.aestronglyMeasurable.smul featureProjection_continuous.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    simp [norm_smul, featureProjection_norm]

/-- The identity `inner ℝ u (densityOperator m v) = ∫ x, m x * (inner ℝ (feature x) u * inner ℝ
(feature x) v)`.
-/
theorem densityOperator_inner {m : ℝ → ℝ} (hm : Integrable m) (u v : FeatureSpace) :
    inner ℝ u (densityOperator m v) =
      ∫ x, m x * (inner ℝ (feature x) u * inner ℝ (feature x) v) := by
  have h := densityOperator_integrable hm
  have he : densityOperator m v = ∫ x, (m x • featureProjection x) v :=
    ContinuousLinearMap.integral_apply h v
  rw [he, ← integral_inner (h.apply_continuousLinearMap v) u]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change inner ℝ u (m x • featureProjection x v) = _
    rw [real_inner_smul_right, featureProjection_inner])

/-- The kernel operator of a nonnegative integrable density is positive. -/
theorem densityOperator_positive {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) :
    (densityOperator m).IsPositive := by
  constructor
  · intro u v
    change inner ℝ (densityOperator m u) v = inner ℝ u (densityOperator m v)
    calc
      _ = inner ℝ v (densityOperator m u) := real_inner_comm _ _
      _ = ∫ x, m x * (inner ℝ (feature x) v * inner ℝ (feature x) u) := densityOperator_inner hm v u
      _ = ∫ x, m x * (inner ℝ (feature x) u * inner ℝ (feature x) v) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by ring)
      _ = _ := (densityOperator_inner hm u v).symm
  · intro u
    change 0 ≤ inner ℝ (densityOperator m u) u
    rw [real_inner_comm, densityOperator_inner hm]
    apply integral_nonneg
    intro x
    exact mul_nonneg (hn x) (mul_self_nonneg _)

end
end PersymmetricExtremals.Chains.Continuum
