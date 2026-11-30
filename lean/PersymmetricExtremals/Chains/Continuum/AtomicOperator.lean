import PersymmetricExtremals.Chains.Continuum.GramSpectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Atomic and matrix eigenspaces agree at every nonzero eigenvalue.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace BigOperators Classical
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

/-- The synthesis operator `c ↦ ∑ i, c i • v i` of a finite family in the feature space.
-/
def familySynthesis (v : ι → FeatureSpace) : EuclideanSpace ℝ ι →L[ℝ] FeatureSpace :=
  ∑ i, InnerProductSpace.rankOne ℝ (v i) (EuclideanSpace.basisFun ι ℝ i)

/-- The identity `familySynthesis v (EuclideanSpace.basisFun ι ℝ i) = v i`. -/
theorem familySynthesis_basis (v : ι → FeatureSpace) (i : ι) :
    familySynthesis v (EuclideanSpace.basisFun ι ℝ i) = v i := by
  simp only [familySynthesis,sum_apply,InnerProductSpace.rankOne_apply]
  have he (j : ι) : inner ℝ (EuclideanSpace.basisFun ι ℝ j) (EuclideanSpace.basisFun ι ℝ i) • v j =
      if j=i then v i else 0 := by
    by_cases h : j=i
    · subst j
      simp
    · rw [(EuclideanSpace.basisFun ι ℝ).orthonormal.inner_eq_zero h]
      simp [h]
  simp only [he]
  simp

/-- The identity `(EuclideanSpace.basisFun ι ℝ).repr ((familySynthesis v).adjoint u) i = inner ℝ
(v i) u`.
-/
theorem familySynthesis_adjoint_coordinate (v : ι → FeatureSpace) (u : FeatureSpace) (i : ι) :
    (EuclideanSpace.basisFun ι ℝ).repr ((familySynthesis v).adjoint u) i = inner ℝ (v i) u := by
  rw [OrthonormalBasis.repr_apply_apply,ContinuousLinearMap.adjoint_inner_right,familySynthesis_basis]

/-- The identity `familySynthesis v ∘L (familySynthesis v).adjoint = ∑ i,
InnerProductSpace.rankOne ℝ (v i) (v i)`.
-/
theorem familySynthesis_gram (v : ι → FeatureSpace) :
    familySynthesis v ∘L (familySynthesis v).adjoint = ∑ i, InnerProductSpace.rankOne ℝ (v i) (v i) := by
  apply ContinuousLinearMap.ext
  intro u
  change familySynthesis v ((familySynthesis v).adjoint u) = _
  rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr ((familySynthesis v).adjoint u),map_sum]
  simp only [map_smul,familySynthesis_basis,familySynthesis_adjoint_coordinate,sum_apply,
    InnerProductSpace.rankOne_apply]

/-- The finite Gram matrix of the synthesis map, with Euclidean coordinates.

The identity `LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
(EuclideanSpace.basisFun ι ℝ).toBasis ((familySynthesis v).adjoint ∘L familySynthesis
v).toLinearMap = (fun i j => inner ℝ (v i) (v j))`.
-/
theorem familySynthesis_matrix (v : ι → FeatureSpace) [DecidableEq ι] :
    LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis
      ((familySynthesis v).adjoint ∘L familySynthesis v).toLinearMap =
        (fun i j => inner ℝ (v i) (v j)) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (EuclideanSpace.basisFun ι ℝ).repr ((familySynthesis v).adjoint (familySynthesis v
    (EuclideanSpace.basisFun ι ℝ j))) i = _
  rw [familySynthesis_adjoint_coordinate,familySynthesis_basis]

/-- The feature vector at the atom `y i`, scaled by the square root of its weight `w i`. -/
def weightedFeature (w y : ι → ℝ) (i : ι) : FeatureSpace := sqrt (w i) • feature (y i)

/-- The kernel operator of the atomic measure with weights `w` and atoms `y`.
-/
def atomicOperator (w y : ι → ℝ) : FeatureSpace →L[ℝ] FeatureSpace :=
  ∑ i, w i • featureProjection (y i)

/-- The weighted exponential-kernel Gram matrix `√(w i) √(w j) e^{-|y i - y j|}` of an atomic measure.
-/
def atomicMatrix (w y : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => sqrt (w i) * sqrt (w j) * exp (-|y i-y j|)

omit [Fintype ι] in
/-- The identity `inner ℝ (weightedFeature w y i) (weightedFeature w y j) = atomicMatrix w y i
j`.
-/
theorem weightedFeature_inner (w y : ι → ℝ) (i j : ι) :
    inner ℝ (weightedFeature w y i) (weightedFeature w y j) = atomicMatrix w y i j := by
  simp only [weightedFeature,real_inner_smul_left,real_inner_smul_right,feature_inner,atomicMatrix]
  ring

/-- The identity `familySynthesis (weightedFeature w y) ∘L (familySynthesis (weightedFeature w
y)).adjoint = atomicOperator w y`.
-/
theorem atomicOperator_gram (w y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    familySynthesis (weightedFeature w y) ∘L (familySynthesis (weightedFeature w y)).adjoint = atomicOperator w y := by
  rw [familySynthesis_gram]
  apply Finset.sum_congr rfl
  intro i _
  apply ContinuousLinearMap.ext
  intro u
  change inner ℝ (weightedFeature w y i) u • weightedFeature w y i = w i • featureProjection (y i) u
  rw [weightedFeature,real_inner_smul_left,smul_smul]
  simp only [featureProjection,InnerProductSpace.rankOne_apply,smul_smul]
  change (sqrt (w i) * inner ℝ (feature (y i)) u * sqrt (w i)) • feature (y i) =
    (w i * inner ℝ (feature (y i)) u) • feature (y i)
  congr 1
  calc
    _ = sqrt (w i)^2 * inner ℝ (feature (y i)) u := by ring
    _ = _ := by rw [sq_sqrt (hw i)]

/-- The identity `LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
(EuclideanSpace.basisFun ι ℝ).toBasis ((familySynthesis (weightedFeature w y)).adjoint ∘L
familySynthesis (weightedFeature w y)).toLinearMap = atomicMatrix w y`.
-/
theorem atomicOperator_matrix (w y : ι → ℝ) [DecidableEq ι] :
    LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis
      ((familySynthesis (weightedFeature w y)).adjoint ∘L familySynthesis (weightedFeature w y)).toLinearMap =
        atomicMatrix w y := by
  rw [familySynthesis_matrix]
  exact funext (fun i => funext (fun j => weightedFeature_inner w y i j))

end
end PersymmetricExtremals.Chains.Continuum
