import PersymmetricExtremals.Chains.SineContinuum.Wronskian

/-! The sine coordinate `X = (log l - log r)/2`, with its explicit formula.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real
set_option backward.isDefEq.respectTransparency false

/-- The sine coordinate `X = (log l - log r)/2`. -/
def X (t : ℝ) : ℝ := (1/2)*(log (l t)-log (r t))

/-- The derivative `HasDerivAt X (SineJacobi.phi t)⁻¹ t`. -/
theorem X_derivative {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt X (SineJacobi.phi t)⁻¹ t := by
  have hd := (((l_derivative ht).log (l_positive ht).ne').sub
    ((r_derivative ht).log (r_positive ht).ne')).const_mul (1/2:ℝ)
  convert hd using 1
  · funext u; rfl
  · rw [phi_product]
    field_simp [(l_positive ht).ne',(r_positive ht).ne']
    have hw := wronskian_eq_two ht
    dsimp [wronskian] at hw
    linear_combination -hw

/-- Continuity on a set: `ContinuousOn X (Ioo (0:ℝ) 1)`. -/
theorem X_continuousOn : ContinuousOn X (Ioo (0:ℝ) 1) :=
  fun _ ht => (X_derivative ht).continuousAt.continuousWithinAt

/-- The sine coordinate `X` is strictly increasing on `(0, 1)`. -/
theorem X_strictMono : StrictMonoOn X (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (0:ℝ) 1) X_continuousOn
  intro t ht
  have hi : t ∈ Ioo (0:ℝ) 1 := interior_subset ht
  rw [(X_derivative hi).deriv]
  exact inv_pos.mpr (SineJacobi.phi_pos hi)

/-- The identity `X (1-t)=-X t`. -/
theorem X_reflect (t : ℝ) : X (1-t)=-X t := by
  dsimp [X,r]
  rw [show 1-(1-t)=t by ring]
  ring

/-- The identity `X t=(1/2)*log (l t/r t)`. -/
theorem X_log_ratio {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : X t=(1/2)*log (l t/r t) := by
  rw [log_div (l_positive ht).ne' (r_positive ht).ne']
  rfl

end
end PersymmetricExtremals.Chains.SineContinuum
