import Mathlib.Analysis.Matrix.PosDef
import PersymmetricExtremals.Operators.Jacobi.Determinant
import PersymmetricExtremals.Operators.Spectral.OperatorNorm
import PersymmetricExtremals.Operators.Jacobi.Prefix
import PersymmetricExtremals.Operators.Jacobi.InverseUniqueness
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! The article's full fiber Y_N, with nonnegative couplings.
-/
namespace PersymmetricExtremals.Chains
noncomputable section
open Polynomial Polynomial.Chebyshev

/-- A finite Jacobi chain. Incoming coupling zero and the unused tails are fixed, so the
representation has N diagonal and N-1 coupling parameters.
-/
@[ext] structure Jacobi (N : ℕ) where
  /-- Jacobi coefficients shared with PersymmetricExtremals.Operators. -/
  data : PersymmetricExtremals.Operators.JacobiData
  /-- Nonnegative squared couplings, allowing reducible matrices when a coupling vanishes. -/
  coupling_nonneg : ∀ i, 0 ≤ data.aSq i
  /-- The unused coupling before the first row is zero. -/
  coupling_zero : data.aSq 0 = 0
  /-- Zero extension of the diagonal beyond the N-dimensional block. -/
  diagonal_tail : ∀ i, N ≤ i → data.b i = 0
  /-- Zero extension of the squared couplings beyond the N-dimensional block. -/
  coupling_tail : ∀ i, N ≤ i → data.aSq i = 0

namespace Jacobi
variable {N : ℕ} (J : Jacobi N)

/-- The `N × N` Jacobi matrix of the chain. -/
def matrix := J.data.matrix 0 N
/-- The Green matrix `(1 - J)⁻¹`. -/
def green := (1-J.matrix)⁻¹
/-- The resolvent energy `∑ i, G_ii²`. -/
def energy : ℝ := ∑ i : Fin N, (J.green i i)^2
/-- All interior couplings are positive. -/
def Irreducible : Prop := ∀ i, 0 < i → i < N → 0 < J.data.aSq i
/-- An irreducible chain with zero diagonal. -/
def Centered : Prop := J.Irreducible ∧ ∀ i < N, J.data.b i = 0

/-- The Jacobi matrix is symmetric. -/
theorem matrix_isHermitian : J.matrix.IsHermitian := J.data.matrix_isHermitian 0 N

end Jacobi

end
end PersymmetricExtremals.Chains
