import PersymmetricExtremals.Chains.Finite.Basic

/-! The positive affine pencils used at both ends of the Jacobi spectrum.
-/
namespace PersymmetricExtremals.Chains.Jacobi
noncomputable section
open PersymmetricExtremals.Operators Polynomial Polynomial.Chebyshev Matrix Unitary
open scoped Matrix ComplexOrder
variable {N : ℕ} (J : Jacobi N)

/-- The positive affine pencils used at both ends of the Jacobi spectrum:
if `a + b x > 0` on the spectrum, then `a + b J` is positive definite.
-/
theorem affine_posDef (a b : ℝ)
    (h : ∀ x ∈ spectrum ℝ J.matrix, 0 < a+b*x) :
    (Matrix.scalar (Fin N) a + b • J.matrix).PosDef := by
  have hM := J.matrix_isHermitian
  have hp : (aeval J.matrix (C a+C b*X)).PosDef := by
    rw [hM.spectral_theorem, Polynomial.aeval_algHom_apply]
    simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, aeval_diagonal,
      RCLike.ofReal_real_eq_id, id_eq, eval_add, eval_mul, eval_C, eval_X]
    apply isUnit_coe.posDef_star_right_conjugate_iff.mpr
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    exact h _ (hM.eigenvalues_mem_spectrum_real i)
  simpa [map_add, map_mul, Polynomial.aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, Matrix.scalar] using hp

end
end PersymmetricExtremals.Chains.Jacobi
