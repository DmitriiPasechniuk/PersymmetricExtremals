import PersymmetricExtremals.Chains.Packing.Coupling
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
import PersymmetricExtremals.Operators.Spectral.OperatorNorm
import PersymmetricExtremals.Chains.Green.Intervals
import PersymmetricExtremals.Chains.Packing.Blocks
import PersymmetricExtremals.Chains.Continuum.SpectralPerturbation
import PersymmetricExtremals.Chains.Continuum.SpectralIdentification
import PersymmetricExtremals.Chains.Continuum.AtomicSpectrum
import PersymmetricExtremals.Chains.Continuum.FiniteSorting
import PersymmetricExtremals.Chains.Continuum.MatrixSpectrum
import PersymmetricExtremals.Chains.Continuum.ReferenceSpectrum

/-! 3 in the irreducible fiber, with the stronger error 2/sqrt(N).
-/
namespace PersymmetricExtremals.Chains.Packing.Jacobi
noncomputable section
open PersymmetricExtremals.Chains.Continuum MeasureTheory Real Set
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} (J : PersymmetricExtremals.Chains.Jacobi N)

/-- The atomic weight `G_ii / N²` of site `i`. -/
def atomicWeight (i : Fin N) : ℝ := J.green i i / (N : ℝ)^2

end
end PersymmetricExtremals.Chains.Packing.Jacobi
