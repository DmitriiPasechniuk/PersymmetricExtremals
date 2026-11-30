import PersymmetricExtremals.Oscillation.PhaseRepresentation
import Mathlib.Topology.Order.IntermediateValue

/-! The restoring solution at angle x/N is rescaled with its
first derivative. Every state, measurability and equation field follows
from the given solution. This allows the ordinary phase to be built
for the finite wave on its Bessel-scaled interval.
-/
namespace PersymmetricExtremals.Oscillation.RestoringSolution
noncomputable section
open Real Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
variable {I : Set ℝ}

/-- The restoring state of the wave at x/N, with its derivative and divided-square potential.
-/
def rescale (S : RestoringSolution I) (N : ℝ) (hN : 0<N) :
    RestoringSolution ((fun x : ℝ => x/N) ⁻¹' I) where
  value := fun x => S.value (x/N)
  slope := fun x => S.slope (x/N)/N
  potential := fun x => S.potential (x/N)/N^2
  value_measurable := S.value_measurable.comp (by fun_prop)
  slope_measurable := by have h := S.slope_measurable; fun_prop
  potential_measurable := by have h := S.potential_measurable; fun_prop
  potential_continuous := by
    intro x hx
    exact ((S.potential_continuous (x/N) hx).comp (f := fun t : ℝ => t/N) (by fun_prop)).div_const _
  first := by
    intro x hx
    simpa only [Function.comp_def,id_eq,one_div,mul_comm,div_eq_mul_inv,mul_one] using
      (S.first (x/N) hx).comp x ((hasDerivAt_id x).div_const N)
  second := by
    intro x hx
    convert ((S.second (x/N) hx).comp x ((hasDerivAt_id x).div_const N)).div_const N using 1
    · rfl
    · simp only [div_eq_mul_inv,one_mul]
      ring
  nontrivial := by
    intro x hx
    rcases S.nontrivial (x/N) hx with h | h
    · exact Or.inl h
    · exact Or.inr (div_ne_zero h hN.ne')

end
end PersymmetricExtremals.Oscillation.RestoringSolution
