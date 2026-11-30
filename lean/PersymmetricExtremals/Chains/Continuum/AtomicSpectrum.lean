import PersymmetricExtremals.Chains.Continuum.AtomicOperator
import PersymmetricExtremals.Chains.Continuum.FiniteTrace
import PersymmetricExtremals.Chains.Continuum.GramEigenvalues
import Mathlib.Analysis.Matrix.Spectrum

/-! Equality of sorted atomic and matrix spectra, including zero padding.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open Real
open scoped InnerProductSpace BigOperators Classical
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix operator equals the finite synthesis Gram operator.

The identity `Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (atomicMatrix w y) = (familySynthesis
(weightedFeature w y)).adjoint ∘L familySynthesis (weightedFeature w y)`.
-/
theorem atomicMatrix_operator (w y : ι → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (atomicMatrix w y) =
      (familySynthesis (weightedFeature w y)).adjoint ∘L familySynthesis (weightedFeature w y) := by
  apply ContinuousLinearMap.coe_injective
  change Matrix.toEuclideanLin (atomicMatrix w y) = _
  rw [← atomicOperator_matrix w y]
  exact (LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
    (EuclideanSpace.basisFun ι ℝ).toBasis).symm_apply_apply _

omit [DecidableEq ι] in
/-- Compactness: `IsCompactOperator (atomicOperator w y)`. -/
theorem atomicOperator_isCompact (w y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    IsCompactOperator (atomicOperator w y) := by
  rw [← atomicOperator_gram w y hw]
  exact (isCompactOperator_of_locallyCompactSpace_rng (familySynthesis (weightedFeature w y))).comp_clm _

omit [DecidableEq ι] in
/-- The atomic kernel operator is positive. -/
theorem atomicOperator_positive (w y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (atomicOperator w y).IsPositive := by
  rw [← atomicOperator_gram w y hw]
  exact ContinuousLinearMap.isPositive_self_comp_adjoint _

omit [DecidableEq ι] in
/-- The trace of the atomic kernel operator is bounded by the total weight. -/
theorem atomicOperator_traceBound (w y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    TraceBound (atomicOperator w y) (∑ i, w i) := by
  have h := traceBound_tsum (f := fun i => w i • featureProjection (y i))
    (Summable.of_finite) (Summable.of_finite) (fun i => by
      simpa only [abs_of_nonneg (hw i),mul_one] using (featureProjection_traceBound (y i)).smul (w i))
  simpa only [tsum_fintype,atomicOperator] using h

/-- The positive spectral data of the atomic kernel operator. -/
def atomicSpectralData (w y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : PositiveSpectralData (atomicOperator w y) :=
  positiveSpectralData _ (atomicOperator_isCompact w y hw) (atomicOperator_positive w y hw)
    (atomicOperator_traceBound w y hw).isTraceClass

/-- The positive spectral data of the atomic Gram matrix, as an operator on Euclidean space.
-/
def atomicMatrixSpectralData (w y : ι → ℝ) : PositiveSpectralData (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (atomicMatrix w y)) :=
  positiveSpectralData _ (isCompactOperator_of_locallyCompactSpace_dom _) (by
    rw [atomicMatrix_operator]; exact ContinuousLinearMap.isPositive_adjoint_comp_self _)
    (euclidean_isTraceClass _)

/-- Equality of sorted atomic and matrix spectra, including zero padding.

The identity `(atomicSpectralData w y hw).eigenvalue = (atomicMatrixSpectralData w
y).eigenvalue`.
-/
theorem atomic_matrix_eigenvalue_eq (w y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (atomicSpectralData w y hw).eigenvalue = (atomicMatrixSpectralData w y).eigenvalue := by
  have h := gram_eigenvalue_eq (familySynthesis (weightedFeature w y))
  rw [← atomicMatrix_operator,atomicOperator_gram w y hw] at h
  exact (h _ _).symm

end
end PersymmetricExtremals.Chains.Continuum
