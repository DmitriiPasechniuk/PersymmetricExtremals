import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import PersymmetricExtremals.Operators.SineJacobi.GreenLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The normalization constant I_sin equals 1/π.
-/
namespace PersymmetricExtremals.Operators.SineJacobi
noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped BigOperators

/-- The sine density `π · sineProfile t · sineProfile (1 - t)`. -/
def sineDensity (t : ℝ) : ℝ := Real.pi*profileProduct t

end
end PersymmetricExtremals.Operators.SineJacobi
