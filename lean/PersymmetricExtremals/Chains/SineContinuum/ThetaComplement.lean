import PersymmetricExtremals.Chains.SineContinuum.ThetaModulus

/-! Inversion and complement identities for the theta modulus, and the elliptic period ratio.
Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Real
set_option backward.isDefEq.respectTransparency false

/--
Poisson inversion turns the complementary modulus into reciprocal nome time.

The identity `thetaModulus v⁻¹ = thetaFour v^2/thetaThree v^2`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem thetaModulus_inversion {v : ℝ} (hv : 0 < v) :
    thetaModulus v⁻¹ = thetaFour v^2/thetaThree v^2 := by
  rw [thetaFour_inversion hv,thetaThree_inversion hv]
  unfold thetaModulus
  field_simp [(sqrt_pos.mpr hv).ne',(gaussianTheta_positive 0 (inv_pos.mpr hv)).ne']

/--
The identity `1-thetaModulus v^2 = thetaModulus v⁻¹^2`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem thetaModulus_complement {v : ℝ} (hv : 0 < v) :
    1-thetaModulus v^2 = thetaModulus v⁻¹^2 := by
  rw [thetaModulus_inversion hv]
  unfold thetaModulus
  have he := theta_quartic hv
  field_simp [(show thetaThree v ≠ 0 from (gaussianTheta_positive 0 hv).ne')]
  nlinarith [he]

/--
The identity `sqrt (1-thetaModulus v^2) = thetaModulus v⁻¹`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem thetaModulus_complement_sqrt {v : ℝ} (hv : 0 < v) :
    sqrt (1-thetaModulus v^2) = thetaModulus v⁻¹ := by rw [thetaModulus_complement hv,sqrt_sq (thetaModulus_positive (inv_pos.mpr hv)).le]

/--
The elliptic period ratio is the positive theta time parameter.

The identity `PersymmetricExtremals.Operators.SineJacobi.ellipticK (thetaModulus v⁻¹) =
v*PersymmetricExtremals.Operators.SineJacobi.ellipticK (thetaModulus v)`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem theta_elliptic_ratio {v : ℝ} (hv : 0 < v) :
    PersymmetricExtremals.Operators.SineJacobi.ellipticK (thetaModulus v⁻¹) =
      v*PersymmetricExtremals.Operators.SineJacobi.ellipticK (thetaModulus v) := by
  rw [theta_ellipticK (inv_pos.mpr hv),theta_ellipticK hv,thetaThree_inversion hv]
  have hs := sq_sqrt hv.le
  field_simp [(sqrt_pos.mpr hv).ne']
  nlinarith [hs]

end
end PersymmetricExtremals.Chains.SineContinuum
