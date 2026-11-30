import PersymmetricExtremals.Chains.Continuum.AtomicSpectrum
import Mathlib.Analysis.Matrix.PosDef

/-! The diagonal matrix's coordinate basis is another complete spectral basis.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open Real
open scoped InnerProductSpace BigOperators Classical
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite matrix spectral data uses mathlib's orthonormal eigenvector basis. -/
def matrixSpectralData (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
    PositiveSpectralData (Matrix.toEuclideanCLM (𝕜 := ℝ) A) where
  Index := ι
  basis := hA.isHermitian.eigenvectorBasis.toHilbertBasis
  eig := hA.isHermitian.eigenvalues
  equation i := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) A).toLinearMap _ = _
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    simp only [OrthonormalBasis.coe_toHilbertBasis]
    apply PiLp.ext
    intro j
    change A.mulVec (hA.isHermitian.eigenvectorBasis i).ofLp j =
      hA.isHermitian.eigenvalues i * (hA.isHermitian.eigenvectorBasis i).ofLp j
    exact congrFun (hA.isHermitian.mulVec_eigenvectorBasis i) j
  nonneg := hA.eigenvalues_nonneg
  summable := Summable.of_finite

/-- Equal characteristic polynomials of positive matrices give equal sorted spectra.

The identity `(matrixSpectralData A hA).eigenvalue = (matrixSpectralData B hB).eigenvalue`.
-/
theorem matrix_eigenvalue_eq_of_charpoly (A B : Matrix ι ι ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : A.charpoly = B.charpoly) : (matrixSpectralData A hA).eigenvalue = (matrixSpectralData B hB).eigenvalue := by
  have he := (hA.isHermitian.eigenvalues_eq_eigenvalues_iff hB.isHermitian).mpr h
  change spectralSorted (Summable.of_finite (f := hA.isHermitian.eigenvalues)) =
    spectralSorted (Summable.of_finite (f := hB.isHermitian.eigenvalues))
  exact congrArg (fun a : ι → ℝ => spectralSorted (Summable.of_finite (f := a))) he

/-- The diagonal matrix's coordinate basis is another complete spectral basis. -/
def diagonalMatrixSpectralData (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    PositiveSpectralData (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal a)) where
  Index := ι
  basis := (EuclideanSpace.basisFun ι ℝ).toHilbertBasis
  eig := a
  equation i := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Matrix.diagonal a)).toLinearMap _ = _
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    simp only [OrthonormalBasis.coe_toHilbertBasis]
    apply PiLp.ext
    intro j
    change (Matrix.diagonal a).mulVec ((EuclideanSpace.basisFun ι ℝ i).ofLp) j =
      a i * (EuclideanSpace.basisFun ι ℝ i).ofLp j
    simp only [Matrix.mulVec_diagonal]
    by_cases h : j=i
    · subst j; rfl
    · simp [EuclideanSpace.basisFun_apply,h]
  nonneg := ha
  summable := Summable.of_finite

/-- The identity `(matrixSpectralData (Matrix.diagonal a) (Matrix.posSemidef_diagonal_iff.mpr
ha)).eigenvalue = spectralSorted (Summable.of_finite (f := a))`.
-/
theorem diagonal_matrix_eigenvalue (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (matrixSpectralData (Matrix.diagonal a) (Matrix.posSemidef_diagonal_iff.mpr ha)).eigenvalue =
      spectralSorted (Summable.of_finite (f := a)) :=
  eigenvalue_basis_independent _ (diagonalMatrixSpectralData a ha)

end
end PersymmetricExtremals.Chains.Continuum
