import PersymmetricExtremals.Chains.SineContinuum.ProfileAbelObjects

/-! The weights in the expansion of the normal on the measure side. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real

/-- The factor multiplying the Abel coefficient in the normal expansion. -/
def profileKappa (j : ℕ) : ℝ := (1-1/(4*profileFrequency j^2))^2

/-- The spectral coefficients of the normal. -/
def profileOmega (j : ℕ) : ℝ := -(3*π/64)*profileKappa j*profileXi j

/-- The consecutive differences of the normal coefficients. -/
def profileDelta (j : ℕ) : ℝ := profileOmega j-profileOmega (j+1)

theorem profileKappa_eigenvalue {j : ℕ} (hj : 1 ≤ j) :
    profileKappa j = (1+(1/((j:ℝ)*(j+1)))/4)^(-2:ℤ) := by
  have hjR : (0:ℝ) < j := by exact_mod_cast (show 0 < j from hj)
  have hp : 0 < (j:ℝ)*(j+1) := by positivity
  have hn : 0 < profileFrequency j := by unfold profileFrequency; positivity
  have he : (1+(1/((j:ℝ)*(j+1)))/4)⁻¹ = 1-1/(4*profileFrequency j^2) := by
    apply inv_eq_of_mul_eq_one_left
    field_simp [hp.ne', hn.ne']
    unfold profileFrequency
    ring
  unfold profileKappa
  rw [show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast, ← inv_pow, he]

end

end PersymmetricExtremals.Chains.SineContinuum
