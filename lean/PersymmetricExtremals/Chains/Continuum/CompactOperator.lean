import PersymmetricExtremals.Chains.Continuum.BasisTrace
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! Compactness of the density operator follows from the closed submodule of compact operators.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

/-- Membership: `(∫ x, f x ∂μ) ∈ S`. -/
theorem integral_mem_closedSubmodule {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) {f : α → E}
    (hf : Integrable f μ) (hm : ∀ᵐ x ∂μ, f x ∈ S) : (∫ x, f x ∂μ) ∈ S := by
  let : IsClosed (S : Set E) := hS
  have he : (fun x => S.mkQL (f x)) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hm] with x hx
    exact Submodule.Quotient.mk_eq_zero S |>.mpr hx
  have h := S.mkQL.integral_comp_comm hf
  rw [integral_congr_ae he, integral_zero] at h
  exact (Submodule.Quotient.mk_eq_zero S).mp h.symm

/-- Compactness: `IsCompactOperator (InnerProductSpace.rankOne ℝ a b)`. -/
theorem rankOne_isCompact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : IsCompactOperator (InnerProductSpace.rankOne ℝ a b) := by
  have h := isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ b)
  simpa only [InnerProductSpace.rankOne_def', ContinuousLinearMap.coe_comp] using
    h.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ a)

/-- Compactness: `IsCompactOperator (featureProjection x)`. -/
theorem featureProjection_isCompact (x : ℝ) : IsCompactOperator (featureProjection x) :=
  rankOne_isCompact _ _

/-- Compactness of the density operator follows from the closed submodule of compact operators.

Compactness: `IsCompactOperator (densityOperator m)`.
-/
theorem densityOperator_isCompact {m : ℝ → ℝ} (hm : Integrable m) : IsCompactOperator (densityOperator m) := by
  let S := compactOperator (RingHom.id ℝ) FeatureSpace FeatureSpace
  apply integral_mem_closedSubmodule S isClosed_setOfPred_isCompactOperator (densityOperator_integrable hm)
  exact Filter.Eventually.of_forall (fun x => (featureProjection_isCompact x).smul (m x))

end
end PersymmetricExtremals.Chains.Continuum
