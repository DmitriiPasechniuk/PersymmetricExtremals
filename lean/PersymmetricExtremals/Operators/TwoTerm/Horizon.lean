import PersymmetricExtremals.Operators.Jacobi.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Canonical extension of a finite recurrence.
-/
namespace PersymmetricExtremals.Chains.Horizon
noncomputable section
open PersymmetricExtremals.Operators
set_option backward.isDefEq.respectTransparency false

/-- The identity `J = K`. -/
@[ext] theorem jacobiData_ext {J K : JacobiData} (hb : J.b = K.b)
    (ha : J.aSq = K.aSq) : J = K := by cases J; cases K; simp_all

end
end PersymmetricExtremals.Chains.Horizon
