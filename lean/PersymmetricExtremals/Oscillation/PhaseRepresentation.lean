import PersymmetricExtremals.Oscillation.PhaseIntegral

/-! The phase integral rotates the normalized
state. Constancy of two explicitly differentiated rotation
invariants proves the representation.
-/
namespace PersymmetricExtremals.Oscillation.RestoringSolution
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
variable {I : Set ℝ} (S : RestoringSolution I)

/-- The normalized state rotated backwards by its constructed phase, first coordinate.
-/
def rotatedCos (base x : ℝ) : ℝ :=
  S.unitCos x*cos (S.phase base x)+S.unitSin x*sin (S.phase base x)

/-- The normalized state rotated backwards by its constructed phase, second coordinate.
-/
def rotatedSin (base x : ℝ) : ℝ :=
  S.unitSin x*cos (S.phase base x)-S.unitCos x*sin (S.phase base x)

/-- Both normalized-state rotation invariants have zero derivative.
-/
theorem rotated_hasDerivAt (hI : Convex ℝ I) {base x : ℝ} (hb : base∈I) (hx : x∈I) :
    HasDerivAt (S.rotatedCos base) 0 x ∧ HasDerivAt (S.rotatedSin base) 0 x := by
  -- All derivatives here come from the state and the convergent phase integral.
  have ht := S.phase_hasDerivAt hI hb hx
  have hC := S.unitCos_hasDerivAt hx
  have hS := S.unitSin_hasDerivAt hx
  constructor
  · convert (hC.mul ht.cos).add (hS.mul ht.sin) using 1
    · rfl
    · ring
  · convert (hS.mul ht.cos).sub (hC.mul ht.sin) using 1
    · rfl
    · ring

/-- Both rotation invariants equal the normalized state at the phase base point.
-/
theorem rotated_eq (hIo : IsOpen I) (hI : Convex ℝ I) {base x : ℝ} (hb : base∈I) (hx : x∈I) :
    S.rotatedCos base x=S.unitCos base ∧ S.rotatedSin base x=S.unitSin base := by
  -- Connectedness turns the zero derivatives into constancy.
  have hC := hIo.is_const_of_deriv_eq_zero hI.isPreconnected
    (fun t ht => ((S.rotated_hasDerivAt hI hb ht).1).differentiableAt.differentiableWithinAt)
    (fun t ht => ((S.rotated_hasDerivAt hI hb ht).1).deriv) hx hb
  have hS := hIo.is_const_of_deriv_eq_zero hI.isPreconnected
    (fun t ht => ((S.rotated_hasDerivAt hI hb ht).2).differentiableAt.differentiableWithinAt)
    (fun t ht => ((S.rotated_hasDerivAt hI hb ht).2).deriv) hx hb
  simpa only [rotatedCos,rotatedSin,S.phase_self,sin_zero,cos_zero,mul_one,mul_zero,
    add_zero,sub_zero] using And.intro hC hS

/-- The normalized state has the sine/cosine representation of its continuous phase.
-/
theorem phase_representation (hIo : IsOpen I) (hI : Convex ℝ I) {base x : ℝ}
    (hb : base∈I) (hx : x∈I) :
    S.unitCos x=S.unitCos base*cos (S.phase base x)-S.unitSin base*sin (S.phase base x) ∧
    S.unitSin x=S.unitSin base*cos (S.phase base x)+S.unitCos base*sin (S.phase base x) := by
  obtain ⟨hC,hS⟩ := S.rotated_eq hIo hI hb hx
  unfold rotatedCos at hC
  unfold rotatedSin at hS
  have ht := Real.sin_sq_add_cos_sq (S.phase base x)
  constructor
  · linear_combination cos (S.phase base x)*hC-sin (S.phase base x)*hS-S.unitCos x*ht
  · linear_combination sin (S.phase base x)*hC+cos (S.phase base x)*hS-S.unitSin x*ht

end
end PersymmetricExtremals.Oscillation.RestoringSolution
