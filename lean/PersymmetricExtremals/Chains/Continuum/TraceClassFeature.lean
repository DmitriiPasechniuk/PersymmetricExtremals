import PersymmetricExtremals.Chains.Continuum.TraceClassTrace
import PersymmetricExtremals.Chains.Continuum.ProjectorNorm
import PersymmetricExtremals.Chains.Continuum.MeasureOperator
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! Identification of the trace-class density operator with the Bochner integral in the
trace-class space.
Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for trace-class
operators. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace BigOperators
set_option backward.isDefEq.respectTransparency false

/-- The feature projection at `x` as a trace-class operator.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
def traceClassFeature (x : ℝ) : TraceClassOperator FeatureSpace :=
  ⟨featureProjection x, (featureProjection_traceBound x).isTraceClass⟩

/-- The identity `‖traceClassFeature x‖ = 1`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
theorem traceClassFeature_norm (x : ℝ) : ‖traceClassFeature x‖ = 1 := by
  rw [TraceClassOperator.norm_def]
  change (nuclearNorm (InnerProductSpace.rankOne ℝ (feature x) (feature x))).toReal = 1
  rw [nuclearNorm_rankOne, feature_norm, mul_one]
  norm_num

/-- Continuity: `Continuous traceClassFeature`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
theorem traceClassFeature_continuous : Continuous traceClassFeature := by
  apply Metric.continuous_iff.mpr
  intro y ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp feature_continuous y (ε/2) (by positivity)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hb := nuclearNorm_toReal_le (featureProjection_difference_traceBound x y)
  change (nuclearNorm (featureProjection x-featureProjection y)).toReal ≤ _ at hb
  rw [dist_eq_norm]
  change (nuclearNorm (featureProjection x-featureProjection y)).toReal < ε
  have he : ‖feature x-feature y‖ < ε/2 := by simpa only [dist_eq_norm] using hd x hx
  linarith

/-- Integrability: `Integrable (fun x => m x • traceClassFeature x)`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
theorem traceClassDensity_integrable {m : ℝ → ℝ} (hm : Integrable m) :
    Integrable (fun x => m x • traceClassFeature x) := by
  apply hm.norm.mono'
  · exact hm.aestronglyMeasurable.smul traceClassFeature_continuous.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x => by rw [norm_smul, traceClassFeature_norm, mul_one])

/-- The density operator as a Bochner integral in the space of trace-class operators.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
def traceClassDensityOperator (m : ℝ → ℝ) : TraceClassOperator FeatureSpace :=
  ∫ x, m x • traceClassFeature x

/-- The identity `(traceClassDensityOperator m).val = densityOperator m`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
theorem traceClassDensityOperator_val {m : ℝ → ℝ} (hm : Integrable m) :
    (traceClassDensityOperator m).val = densityOperator m :=
  ((TraceClassOperator.toOperator FeatureSpace).integral_comp_comm
    (traceClassDensity_integrable hm)).symm
/-- The identity `TraceClassOperator.trace b (traceClassDensityOperator m) = ∫ x, m x`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
theorem traceClassDensityOperator_trace {ι : Type*} (b : HilbertBasis ι ℝ FeatureSpace)
    {m : ℝ → ℝ} (hm : Integrable m) :
    TraceClassOperator.trace b (traceClassDensityOperator m) = ∫ x, m x := by
  rw [TraceClassOperator.trace_apply, traceClassDensityOperator_val hm]
  exact densityOperator_trace b hm

end
end PersymmetricExtremals.Chains.Continuum
