import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-! A block polynomial expressed in the physical spectral variable lambda.
-/
namespace PersymmetricExtremals.Operators
noncomputable section
open Polynomial
open scoped Polynomial

/-- Jacobi recurrence data. `aSq s` is the squared coupling between sites s-1 and s. -/
structure JacobiData where
  /-- Diagonal Jacobi coefficients. -/
  b : ℕ → ℝ
  /-- Coefficients representing squared off-diagonal couplings. Determinant recursions use these values algebraically; admissibility imposes nonnegativity. -/
  aSq : ℕ → ℝ

namespace JacobiData

/-- Monic continuants of a contiguous block, with its start and length explicit. -/
def block (J : JacobiData) (a : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C (J.b a)
  | n + 2 => (X - C (J.b (a + n + 1))) * J.block a (n + 1) -
      C (J.aSq (a + n + 1)) * J.block a n

/-- The monic characteristic polynomial of the leading `n × n` block. -/
def leading (J : JacobiData) (n : ℕ) : ℝ[X] := J.block 0 n

/-- The identity `J.leading 0 = 1`. -/
@[simp] theorem leading_zero (J : JacobiData) : J.leading 0 = 1 := rfl
/-- The identity `J.leading 1 = X - C (J.b 0)`. -/
@[simp] theorem leading_one (J : JacobiData) : J.leading 1 = X - C (J.b 0) := rfl

end JacobiData
end
end PersymmetricExtremals.Operators
