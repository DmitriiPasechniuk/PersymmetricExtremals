import PersymmetricExtremals.Chains.SineJacobi.Density

/-! The printed energy formula, with its parameter convention.
-/
namespace PersymmetricExtremals.Chains.SineJacobi
noncomputable section
open Real Set MeasureTheory

/-- The complete elliptic integral in the parameter convention of PersymmetricExtremals.Chains. -/
def ellipticK (s : ℝ) : ℝ := ∫ θ in (0:ℝ)..(π/2), 1/sqrt (1-s*sin θ^2)

/-- The identity `ellipticK (k^2) = PersymmetricExtremals.Operators.SineJacobi.ellipticK k`. -/
theorem ellipticK_square (k : ℝ) : ellipticK (k^2) = PersymmetricExtremals.Operators.SineJacobi.ellipticK k := by simp only [ellipticK, PersymmetricExtremals.Operators.SineJacobi.ellipticK]

/-- The bound `0 < phi t`. -/
theorem phi_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < phi t :=
  mul_pos pi_pos (mul_pos (PersymmetricExtremals.Operators.SineJacobi.sineProfile_pos ht)
    (PersymmetricExtremals.Operators.SineJacobi.sineProfile_pos ⟨by linarith [ht.2], by linarith [ht.1]⟩))

end
end PersymmetricExtremals.Chains.SineJacobi
