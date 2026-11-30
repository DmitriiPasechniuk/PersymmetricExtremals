import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! A common interface records classical restoring solutions and their
first derivatives on a specified interval. The Bessel and finite Jacobi
solutions instantiate it from their equations and simple-zero theorems.
Source: the classical amplitude/phase transformation for a nontrivial real second-order ODE.
-/
namespace PersymmetricExtremals.Oscillation
noncomputable section
open Real Set MeasureTheory

/-- A nontrivial classical restoring solution on a specified physical domain.
-/
structure RestoringSolution (I : Set ℝ) where
  /-- The value of the real solution of the differential equation. -/
  value : ℝ → ℝ
  /-- Its ordinary derivative. -/
  slope : ℝ → ℝ
  /-- The restoring coefficient in the equation. -/
  potential : ℝ → ℝ
  /-- Global measurability of the solution, for the phase integrals. -/
  value_measurable : Measurable value
  /-- Global measurability of the slope, for the phase integrals. -/
  slope_measurable : Measurable slope
  /-- Global measurability of the restoring coefficient. -/
  potential_measurable : Measurable potential
  /-- Continuity of the restoring coefficient at every physical interior point. -/
  potential_continuous : ∀ x∈I,ContinuousAt potential x
  /-- The given slope is the ordinary derivative of the solution. -/
  first : ∀ x∈I,HasDerivAt value (slope x) x
  /-- The slope satisfies the second-order restoring equation. -/
  second : ∀ x∈I,HasDerivAt slope (-potential x*value x) x
  /-- The state never has both coordinates zero. -/
  nontrivial : ∀ x∈I,value x≠0 ∨ slope x≠0

namespace RestoringSolution
variable {I : Set ℝ} (S : RestoringSolution I)

/-- The Euclidean squared length of the value/slope state.
-/
def energy (x : ℝ) : ℝ := S.value x^2+S.slope x^2

/-- The positive Euclidean amplitude of the state.
-/
def amplitude (x : ℝ) : ℝ := √(S.energy x)

/-- The amplitude is strictly positive at every physical point.
-/
theorem energy_pos {x : ℝ} (hx : x∈I) : 0<S.energy x := by
  rcases S.nontrivial x hx with hf | hg
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hf) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hg)

/-- The amplitude is strictly positive throughout the physical domain.
-/
theorem amplitude_pos {x : ℝ} (hx : x∈I) : 0<S.amplitude x := Real.sqrt_pos.mpr (S.energy_pos hx)

/-- The square of the amplitude is the state energy.
-/
theorem amplitude_sq {x : ℝ} (hx : x∈I) : S.amplitude x^2=S.value x^2+S.slope x^2 :=
  Real.sq_sqrt (S.energy_pos hx).le

/-- The derivative of the state energy.
-/
theorem energy_hasDerivAt {x : ℝ} (hx : x∈I) :
    HasDerivAt S.energy (2*(1-S.potential x)*S.value x*S.slope x) x := by
  convert ((S.first x hx).pow 2).add ((S.second x hx).pow 2) using 1
  · rfl
  · norm_num only [Nat.reduceSub,Nat.cast_ofNat,pow_one]
    ring

/-- The derivative of the positive amplitude.
-/
theorem amplitude_hasDerivAt {x : ℝ} (hx : x∈I) :
    HasDerivAt S.amplitude ((1-S.potential x)*S.value x*S.slope x/S.amplitude x) x := by
  convert (Real.hasDerivAt_sqrt (S.energy_pos hx).ne').comp x (S.energy_hasDerivAt hx) using 1
  · rfl
  · dsimp [amplitude]
    ring

end RestoringSolution
end
end PersymmetricExtremals.Oscillation
