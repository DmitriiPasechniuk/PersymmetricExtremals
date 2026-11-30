import PersymmetricExtremals.Chains.Continuum.KernelOperator
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Equality of nonzero eigenvalue multiplicities for the continuum density.
Source: Riesz and Sz.-Nagy, Functional Analysis — nonzero spectra of Gram operators. The needed form
is proved here.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open Module Module.End
set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]

/-- AB and BA have linearly equivalent eigenspaces at every nonzero eigenvalue. This equivalence
preserves multiplicities without choosing eigenvectors.

Source: Riesz and Sz.-Nagy, Functional Analysis — nonzero spectra of Gram operators.
-/
def gramEigenspaceEquiv (A : E →ₗ[ℝ] F) (B : F →ₗ[ℝ] E) {μ : ℝ} (hμ : μ ≠ 0) :
    eigenspace (B.comp A) μ ≃ₗ[ℝ] eigenspace (A.comp B) μ where
  toFun u := ⟨A u, by
    rw [mem_eigenspace_iff]
    change A (B (A u)) = μ • A u
    have hu : B (A u) = μ • (u : E) := mem_eigenspace_iff.mp u.property
    rw [hu, map_smul]⟩
  invFun v := ⟨μ⁻¹ • B v, by
    rw [mem_eigenspace_iff]
    change B (A (μ⁻¹ • B v)) = μ • (μ⁻¹ • B v)
    have hv : A (B v) = μ • (v : F) := mem_eigenspace_iff.mp v.property
    simp only [map_smul, hv, smul_smul, inv_mul_cancel₀ hμ, mul_inv_cancel₀ hμ, one_smul]⟩
  left_inv u := by
    apply Subtype.ext
    change μ⁻¹ • B (A u) = (u : E)
    have hu : B (A u) = μ • (u : E) := mem_eigenspace_iff.mp u.property
    rw [hu, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  right_inv v := by
    apply Subtype.ext
    change A (μ⁻¹ • B v) = (v : F)
    have hv : A (B v) = μ • (v : F) := mem_eigenspace_iff.mp v.property
    rw [map_smul, hv, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  map_add' u v := by
    apply Subtype.ext
    exact A.map_add _ _
  map_smul' c u := by
    apply Subtype.ext
    exact A.map_smul c u

end
end PersymmetricExtremals.Chains.Continuum
