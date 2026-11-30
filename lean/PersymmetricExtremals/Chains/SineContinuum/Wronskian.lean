import PersymmetricExtremals.Chains.SineContinuum.Profiles
import PersymmetricExtremals.Chains.SineContinuum.LegendreIdentity

/-! The Wronskian of the zero-energy solutions is constant and equal to two, by the
complementary elliptic identity and the endpoint normalization.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open PersymmetricExtremals.Operators.SineJacobi Set Real
set_option backward.isDefEq.respectTransparency false

/-- Membership: `sqrt 2/2 ∈ Ioo (0:ℝ) 1`. -/
private theorem half_modulus_mem : sqrt 2/2 ∈ Ioo (0:ℝ) 1 := by
  have hp : 0 < sqrt (2:ℝ) := sqrt_pos.mpr (by norm_num)
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor <;> nlinarith

/-- The identity `(sqrt 2/2)^2=(1/2:ℝ)`. -/
private theorem half_modulus_square : (sqrt 2/2)^2=(1/2:ℝ) := by
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith

/-- The identity `l (1/2)=(2/π)*ellipticK (sqrt 2/2)`. -/
theorem l_midpoint : l (1/2)=(2/π)*ellipticK (sqrt 2/2) := by
  rw [l_formula,SineJacobi.ellipticK_square]
  rw [show π*(1/2)=π/2 by ring,show π/2/2=π/4 by ring,sin_pi_div_two,sqrt_one,
    sin_pi_div_four,mul_one]

/-- The identity `l₁ (1/2)=(sqrt 2/2)*ellipticK₁ (sqrt 2/2)`. -/
theorem l₁_midpoint : l₁ (1/2)=(sqrt 2/2)*ellipticK₁ (sqrt 2/2) := by
  dsimp [l₁,sineProfile₁,profileWeight₁,profileWeight,profileElliptic,profileElliptic₁,
    profileModulus,profileModulus₁]
  rw [show π*(1/2)=π/2 by ring,show π/2/2=π/4 by ring,
    cos_pi_div_two,sin_pi_div_two,sin_pi_div_four,cos_pi_div_four,sqrt_one]
  field_simp [(sqrt_pos.mpr pi_pos).ne']
  ring

/-- The identity `(sqrt 2/2)*ellipticK (sqrt 2/2)*ellipticK₁ (sqrt 2/2)=π/2`. -/
private theorem midpoint_product :
    (sqrt 2/2)*ellipticK (sqrt 2/2)*ellipticK₁ (sqrt 2/2)=π/2 := by
  -- Apply
  -- `half_modulus_mem`,
  -- `PersymmetricExtremals.Chains.SineContinuum.complementary`,
  -- `half_modulus_square`
  -- to the displayed hypotheses, then match the resulting expression to the goal.
  have hk := half_modulus_mem
  have hk' : |sqrt (2:ℝ)/2| < 1 := by rw [abs_of_pos hk.1]; exact hk.2
  have hc : complementary (sqrt 2/2)=sqrt 2/2 := by
    rw [complementary,show 1-(sqrt 2/2)^2=(sqrt 2/2)^2 by rw [half_modulus_square]; norm_num,
      sqrt_sq hk.1.le]
  have h := ellipticLegendre_identity hk
  dsimp [ellipticLegendre] at h
  rw [hc,ellipticE_eq _ hk',half_modulus_square] at h
  nlinarith [h]

/-- The Wronskian of the zero-energy solutions equals two, by the complementary elliptic
identity and the endpoint normalization.

The identity `wronskian t=2`.
-/
theorem wronskian_eq_two {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : wronskian t=2 := by
  rw [wronskian_constant ht]
  dsimp [wronskian,r,r₁]
  rw [show (1:ℝ)-1/2=1/2 by ring,l_midpoint,l₁_midpoint]
  field_simp
  linear_combination 4*midpoint_product

end
end PersymmetricExtremals.Chains.SineContinuum
