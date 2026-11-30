import PersymmetricExtremals.Chains.Continuum.GramEigenvalues
import PersymmetricExtremals.Chains.Continuum.AtomicOperator

/-! The article's two continuum operators have equal sorted spectra, with the same zero-padding
convention even when their kernels differ.
Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory. The needed
form is proved here.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open MeasureTheory

/-- The positive spectral data of the density operator.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
def densitySpectralData {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) :
    PositiveSpectralData (densityOperator m) :=
  positiveSpectralData _ (densityOperator_isCompact hm) (densityOperator_positive hm hn)
    (densityOperator_isTraceClass hm)

/-- The article's two continuum operators have equal sorted spectra, with the same zero-padding
convention even when their kernels differ.

The identity `D.eigenvalue = kernelEigenvalue hm hn`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem density_kernel_eigenvalue_eq {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x)
    (D : PositiveSpectralData (densityOperator m)) : D.eigenvalue = kernelEigenvalue hm hn := by
  have h := gram_eigenvalue_eq (evaluationOperator hm hn)
  rw [evaluationOperator_adjoint_comp] at h
  exact h D (kernelSpectralData hm hn)

end
end PersymmetricExtremals.Chains.Continuum
