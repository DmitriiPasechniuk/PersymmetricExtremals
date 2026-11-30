import PersymmetricExtremals.Oscillation.NormalizedFrame
import Mathlib.Analysis.Calculus.MeanValue

/-! The phase is the integral of the normalized-state rotation
speed. Its derivative is proved by the fundamental theorem of calculus,
with interval integrability and measurability.
-/
namespace PersymmetricExtremals.Oscillation.RestoringSolution
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
variable {I : Set ℝ} (S : RestoringSolution I)

/-- The phase increment of the restoring solution from a base point.
-/
def phase (base x : ℝ) : ℝ := ∫ t in base..x,S.phaseDensity t

/-- The phase speed is measurable on the real line.
-/
theorem phaseDensity_measurable : Measurable S.phaseDensity := by
  have hf := S.value_measurable
  have hg := S.slope_measurable
  have hq := S.potential_measurable
  unfold phaseDensity amplitude energy
  fun_prop

/-- The rotation speed is continuous at every physical domain point.
-/
theorem phaseDensity_continuousAt {x : ℝ} (hx : x∈I) : ContinuousAt S.phaseDensity x := by
  have hf := (S.first x hx).continuousAt
  have hg := (S.second x hx).continuousAt
  have hq := S.potential_continuous x hx
  have hr := (S.amplitude_hasDerivAt hx).continuousAt
  exact ((hg.pow 2).add (hq.mul (hf.pow 2))).div (hr.pow 2)
    (pow_ne_zero 2 (S.amplitude_pos hx).ne')

/-- The phase integral over any physical joining interval is convergent.
-/
theorem phase_intervalIntegrable (hI : Convex ℝ I) {base x : ℝ} (hb : base∈I) (hx : x∈I) :
    IntervalIntegrable S.phaseDensity volume base x := by
  have hc : ContinuousOn S.phaseDensity (uIcc base x) := fun t ht =>
    (S.phaseDensity_continuousAt (hI.ordConnected.uIcc_subset hb hx ht)).continuousWithinAt
  exact hc.intervalIntegrable

/-- The derivative of the phase is the normalized-state rotation speed.
-/
theorem phase_hasDerivAt (hI : Convex ℝ I) {base x : ℝ} (hb : base∈I) (hx : x∈I) :
    HasDerivAt (S.phase base) (S.phaseDensity x) x := by
  exact intervalIntegral.integral_hasDerivAt_right (S.phase_intervalIntegrable hI hb hx)
    S.phaseDensity_measurable.stronglyMeasurable.stronglyMeasurableAtFilter
    (S.phaseDensity_continuousAt hx)

/-- The phase increment is zero at its base point.
-/
theorem phase_self (base : ℝ) : S.phase base base=0 := by
  simp only [phase,intervalIntegral.integral_same]

end
end PersymmetricExtremals.Oscillation.RestoringSolution
