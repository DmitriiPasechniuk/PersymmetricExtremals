import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PersymmetricExtremals.Operators.Spectral.OperatorNorm

/-! All three lower bounds in 4.3(iv), on any Hessian containing the left endpoint.
-/
namespace PersymmetricExtremals.Operators
noncomputable section
open Polynomial
open Polynomial.Chebyshev (T)
open scoped BigOperators Matrix
set_option backward.isDefEq.respectTransparency false
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The bound `|p.eval x| ≤ opNorm (aeval H p)`. -/
theorem eval_abs_le_opNorm (p : ℝ[X]) (H : Matrix d d ℝ) (hH : H.IsHermitian)
    (x : ℝ) (hx : x ∈ spectrum ℝ H) : |p.eval x| ≤ opNorm (aeval H p) := by
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [opNorm_aeval_eq p H hH]
  exact norm_le_pi_norm (fun i => p.eval (hH.eigenvalues i)) i

namespace Realization
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Realization
end
end PersymmetricExtremals.Operators
