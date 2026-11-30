import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import PersymmetricExtremals.Operators.Jacobi.Determinant
import PersymmetricExtremals.Operators.Jacobi.SpectralWeights
import PersymmetricExtremals.Operators.Spectral.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic
import PersymmetricExtremals.Operators.Jacobi.Basic
import PersymmetricExtremals.Operators.TwoTerm.Horizon
import PersymmetricExtremals.Chains.Finite.Basic
import PersymmetricExtremals.Chains.Green.Positivity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PersymmetricExtremals.Operators.Jacobi.Resolvent
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import PersymmetricExtremals.Operators.Spectral.Basis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import PersymmetricExtremals.Chains.Green.SpectralCoordinates

/-! The normalized eigenvalues are in strictly decreasing order.
-/
namespace PersymmetricExtremals.Chains.Jacobi
noncomputable section
open PersymmetricExtremals.Operators Polynomial Real
open scoped BigOperators Matrix
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} (J : Jacobi N)

/-- The Green matrix scaled by `1/N²`. -/
def normalizedGreen := ((N:ℝ)^2)⁻¹ • J.green

end
end PersymmetricExtremals.Chains.Jacobi
