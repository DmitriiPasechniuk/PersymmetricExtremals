import PersymmetricExtremals.Operators.Spectral.Basis
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Spectral calculus bound for any polynomial, in the Euclidean operator norm.
Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison. The needed form is proved here.
-/
namespace PersymmetricExtremals.Operators
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator
open Polynomial
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The Euclidean operator norm of a real matrix.

Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison.
-/
def opNorm (M : Matrix d d ℝ) : ℝ := ‖M‖

/-- The identity `aeval (Matrix.diagonal v) p = Matrix.diagonal (fun i => p.eval (v i))`.

Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison.
-/
theorem aeval_diagonal (p : ℝ[X]) (v : d → ℝ) :
    aeval (Matrix.diagonal v) p = Matrix.diagonal (fun i => p.eval (v i)) := by
  have h := Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom (n := d) (α := ℝ) ℝ) v p
  simpa only [Matrix.diagonalAlgHom_apply, Polynomial.aeval_pi_apply,
    Polynomial.coe_aeval_eq_eval] using h

/-- The identity `opNorm (aeval H p) = ‖fun i => p.eval (hH.eigenvalues i)‖`.

Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison.
-/
theorem opNorm_aeval_eq (p : ℝ[X]) (H : Matrix d d ℝ) (hH : H.IsHermitian) :
    opNorm (aeval H p) = ‖fun i => p.eval (hH.eigenvalues i)‖ := by
  conv_lhs => rw [hH.spectral_theorem, Polynomial.aeval_algHom_apply]
  simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
    id_eq, aeval_diagonal, opNorm]
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]

end
end PersymmetricExtremals.Operators
