import PersymmetricExtremals.Oscillation.Restoring

/-! The value/slope state is normalized by its positive
amplitude. Its derivatives give a rotating unit frame and
the phase speed. These identities are proved before any
continuous Pruefer angle is constructed.
-/
namespace PersymmetricExtremals.Oscillation
noncomputable section
open Real Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

/-- Exact scalar quotient algebra for the cosine coordinate of a restoring state.
-/
theorem cosine_quotient_algebra {f g q r : ℝ} (hr : r≠0) (he : r^2=f^2+g^2) :
    ((-q*f)*r-g*((1-q)*f*g/r))/r^2= -((g^2+q*f^2)/r^2)*(f/r) := by
  field_simp [hr]
  linear_combination -q*f*he

/-- Exact scalar quotient algebra for the sine coordinate of a restoring state.
-/
theorem sine_quotient_algebra {f g q r : ℝ} (hr : r≠0) (he : r^2=f^2+g^2) :
    (g*r-f*((1-q)*f*g/r))/r^2=((g^2+q*f^2)/r^2)*(g/r) := by
  field_simp [hr]
  linear_combination g*he

namespace RestoringSolution
variable {I : Set ℝ} (S : RestoringSolution I)

/-- The normalized slope coordinate of the restoring state.
-/
def unitCos (x : ℝ) : ℝ := S.slope x/S.amplitude x

/-- The normalized value coordinate of the restoring state.
-/
def unitSin (x : ℝ) : ℝ := S.value x/S.amplitude x

/-- The normalized-state rotation speed, defined directly from the solution and coefficient.
-/
def phaseDensity (x : ℝ) : ℝ :=
  (S.slope x^2+S.potential x*S.value x^2)/S.amplitude x^2

/-- The normalized state lies on the unit circle at every physical point.
-/
theorem unit_circle {x : ℝ} (hx : x∈I) : S.unitCos x^2+S.unitSin x^2=1 := by
  unfold unitCos unitSin
  rw [div_pow,div_pow,← add_div,S.amplitude_sq hx]
  have he := S.energy_pos hx
  change 0<S.value x^2+S.slope x^2 at he
  rw [add_comm (S.slope x^2),div_self he.ne']

/-- The normalized cosine coordinate has the exact rotating-frame derivative.
-/
theorem unitCos_hasDerivAt {x : ℝ} (hx : x∈I) :
    HasDerivAt S.unitCos (-S.phaseDensity x*S.unitSin x) x := by
  convert (S.second x hx).div (S.amplitude_hasDerivAt hx) (S.amplitude_pos hx).ne' using 1
  · rfl
  · exact (cosine_quotient_algebra (S.amplitude_pos hx).ne' (S.amplitude_sq hx)).symm

/-- The normalized sine coordinate has the exact rotating-frame derivative.
-/
theorem unitSin_hasDerivAt {x : ℝ} (hx : x∈I) :
    HasDerivAt S.unitSin (S.phaseDensity x*S.unitCos x) x := by
  convert (S.first x hx).div (S.amplitude_hasDerivAt hx) (S.amplitude_pos hx).ne' using 1
  · rfl
  · exact (sine_quotient_algebra (S.amplitude_pos hx).ne' (S.amplitude_sq hx)).symm

/-- The phase speed has its exact perturbation-of-one form.
-/
theorem phaseDensity_eq {x : ℝ} (hx : x∈I) :
    S.phaseDensity x=1+(S.potential x-1)*S.unitSin x^2 := by
  have he := S.unit_circle hx
  unfold unitCos unitSin at he
  unfold phaseDensity unitSin
  rw [div_pow,div_pow] at he
  rw [div_pow]
  have hr : S.amplitude x^2≠0 := pow_ne_zero 2 (S.amplitude_pos hx).ne'
  field_simp [hr] at he ⊢
  linear_combination he

end RestoringSolution
end
end PersymmetricExtremals.Oscillation
