import PersymmetricExtremals.Chains.Green.NormalizedSpectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import PersymmetricExtremals.Operators.Jacobi.Determinant
import PersymmetricExtremals.Operators.Spectral.OperatorNorm
import PersymmetricExtremals.Chains.Finite.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The finite Green spectrum, padded with zeros.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open Real Filter
open scoped BigOperators Topology
set_option backward.isDefEq.respectTransparency false

/-- The limiting spectrum, indexed from zero. -/
def referenceEigenvalue (j : ℕ) : ℝ := 8 / (Real.pi ^ 2 * (2 * (j : ℝ) + 1) ^ 2)

/-- The bound `0 < referenceEigenvalue j`. -/
theorem referenceEigenvalue_pos (j : ℕ) : 0 < referenceEigenvalue j := by
  unfold referenceEigenvalue
  positivity

/-- The identity `referenceEigenvalue j = 2 / (Real.pi ^ 2 * ((j : ℝ) + 1 / 2) ^ 2)`. -/
theorem referenceEigenvalue_eq (j : ℕ) :
    referenceEigenvalue j = 2 / (Real.pi ^ 2 * ((j : ℝ) + 1 / 2) ^ 2) := by
  unfold referenceEigenvalue
  field_simp
  ring

end
end PersymmetricExtremals.Chains.Continuum
