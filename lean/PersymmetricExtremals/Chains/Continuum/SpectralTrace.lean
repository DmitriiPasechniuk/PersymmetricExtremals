import PersymmetricExtremals.Chains.Continuum.SpectralOrder

/-! Trace in every Hilbert basis, derived from the positive eigenbasis.
Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory. The needed
form is proved here.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open scoped InnerProductSpace BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Trace in every Hilbert basis, derived from the positive eigenbasis.

The series identity `HasSum (fun j => inner ℝ (c j) (T (c j))) (∑' i, D.eig
i)`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem PositiveSpectralData.hasSum_trace {T : E →L[ℝ] E} (D : PositiveSpectralData T)
    {κ : Type*} (c : HilbertBasis κ ℝ E) :
    HasSum (fun j => inner ℝ (c j) (T (c j))) (∑' i, D.eig i) := by
  have hs (i : D.Index) : HasSum (fun j => D.eig i * inner ℝ (D.basis i) (c j)^2) (D.eig i) := by
    have h := (basis_hasSum_sq c (D.basis i)).mul_left (D.eig i)
    simpa only [real_inner_comm (c _) (D.basis i),D.basis.orthonormal.norm_eq_one,one_pow,mul_one] using h
  have hprod : Summable (fun p : D.Index × κ => D.eig p.1 * inner ℝ (D.basis p.1) (c p.2)^2) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (D.nonneg p.1) (sq_nonneg _))).mpr
    exact ⟨fun i => (hs i).summable,by simpa only [(hs _).tsum_eq] using D.summable⟩
  have ht (j : κ) := eigenbasis_quadratic_hasSum D.basis T D.equation (c j)
  have hsum : Summable (fun j => inner ℝ (c j) (T (c j))) := by
    have h := hprod.prod_symm.prod
    change Summable (fun j => ∑' i, D.eig i * inner ℝ (D.basis i) (c j)^2) at h
    simpa only [(ht _).tsum_eq] using h
  apply hsum.hasSum_iff.mpr
  calc
    _ = ∑' j, ∑' i, D.eig i * inner ℝ (D.basis i) (c j)^2 := tsum_congr (fun j => (ht j).tsum_eq.symm)
    _ = ∑' i, ∑' j, D.eig i * inner ℝ (D.basis i) (c j)^2 := hprod.tsum_comm
    _ = _ := tsum_congr (fun i => (hs i).tsum_eq)

/-- The series identity `HasSum (fun j => inner ℝ (c j) (T (c j))) (∑' n,
D.eigenvalue n)`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem PositiveSpectralData.hasSum_trace_eigenvalues {T : E →L[ℝ] E} (D : PositiveSpectralData T)
    {κ : Type*} (c : HilbertBasis κ ℝ E) :
    HasSum (fun j => inner ℝ (c j) (T (c j))) (∑' n, D.eigenvalue n) := by
  rw [D.eigenvalue_tsum]
  exact D.hasSum_trace c

end
end PersymmetricExtremals.Chains.Continuum
