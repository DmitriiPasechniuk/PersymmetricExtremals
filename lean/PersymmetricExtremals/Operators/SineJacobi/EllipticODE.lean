import PersymmetricExtremals.Operators.SineJacobi.EllipticDerivatives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The elliptic integral satisfies the complete second-order equation on |k|<1.
Source: NIST Digital Library of Mathematical Functions, Chapter 19 — complete elliptic integral
differential equation. The needed form is proved here.
-/
namespace PersymmetricExtremals.Operators.SineJacobi
noncomputable section
open Real Set MeasureTheory

/-- The boundary term in the differential equation of `K(k)`.

Source: NIST Digital Library of Mathematical Functions, Chapter 19 — complete elliptic integral
differential equation.
-/
def ellipticBoundary (k theta : ℝ) : ℝ :=
  sin theta*cos theta/Real.sqrt (1-k^2*sin theta^2)^3
/-- The `θ`-derivative of the boundary term.

Source: NIST Digital Library of Mathematical Functions, Chapter 19 — complete elliptic integral
differential equation.
-/
def ellipticBoundary₁ (k theta : ℝ) : ℝ :=
  (cos theta^2-sin theta^2)/Real.sqrt (1-k^2*sin theta^2)^3 +
    3*k^2*sin theta^2*cos theta^2/Real.sqrt (1-k^2*sin theta^2)^5

/-- The derivative `HasDerivAt (ellipticBoundary k) (ellipticBoundary₁
k theta) theta`.

Source: NIST Digital Library of Mathematical Functions, Chapter 19 — complete elliptic integral
differential equation.
-/
theorem ellipticBoundary_deriv (k theta : ℝ) (hk : |k| < 1) :
    HasDerivAt (ellipticBoundary k) (ellipticBoundary₁ k theta) theta := by
  have hd : HasDerivAt (fun theta : ℝ => 1-k^2*sin theta^2)
      (-2*k^2*sin theta*cos theta) theta := by
    convert (hasDerivAt_const theta (1:ℝ)).sub
      (((hasDerivAt_sin theta).pow 2).const_mul (k^2)) using 1 ; ring
  have hp := elliptic_den_pos k theta hk
  have hr := hd.sqrt hp.ne'
  have hs := (Real.sqrt_pos.mpr hp).ne'
  have hb := ((hasDerivAt_sin theta).mul (hasDerivAt_cos theta)).div
    (hr.pow 3) (pow_ne_zero 3 hs)
  convert hb using 1
  · rfl
  · unfold ellipticBoundary₁
    simp only [Pi.pow_apply, Pi.mul_apply]
    generalize Real.sqrt (1-k^2*sin theta^2) = r at hs ⊢
    field_simp [hs]
    ring

/-- The identity `k*(1-k^2)*ellipticIntegrand₂ k theta + (1-3*k^2)*ellipticIntegrand₁ k theta -
k*ellipticIntegrand k theta = -k*ellipticBoundary₁ k theta`.

Source: NIST Digital Library of Mathematical Functions, Chapter 19 — complete elliptic integral
differential equation.
-/
theorem elliptic_ode_integrand (k theta : ℝ) (hk : |k| < 1) :
    k*(1-k^2)*ellipticIntegrand₂ k theta +
      (1-3*k^2)*ellipticIntegrand₁ k theta - k*ellipticIntegrand k theta =
        -k*ellipticBoundary₁ k theta := by
  have hp := elliptic_den_pos k theta hk
  have hs := (Real.sqrt_pos.mpr hp).ne'
  have hroot := Real.sq_sqrt hp.le
  have hcos : cos theta^2 = 1-sin theta^2 := by nlinarith [sin_sq_add_cos_sq theta]
  unfold ellipticIntegrand ellipticIntegrand₁ ellipticIntegrand₂ ellipticBoundary₁
  rw [hcos]
  generalize sin theta = s at hroot hs ⊢
  generalize Real.sqrt (1-k^2*s^2) = r at hroot hs ⊢
  field_simp [hs]
  rw [show r^4 = (r^2)^2 by ring, hroot]
  ring

/-- The identity `(∫ theta in (0:ℝ)..(Real.pi/2), ellipticBoundary₁ k theta) = 0`.

Source: NIST Digital Library of Mathematical Functions, Chapter 19 — complete elliptic integral
differential equation.
-/
theorem ellipticBoundary_integral (k : ℝ) (hk : |k| < 1) :
    (∫ theta in (0:ℝ)..(Real.pi/2), ellipticBoundary₁ k theta) = 0 := by
  have hc : Continuous (ellipticBoundary₁ k) := by
    unfold ellipticBoundary₁
    apply Continuous.add
    · apply Continuous.div (by fun_prop) (by fun_prop)
      intro theta
      exact pow_ne_zero 3 (Real.sqrt_pos.mpr (elliptic_den_pos k theta hk)).ne'
    · apply Continuous.div (by fun_prop) (by fun_prop)
      intro theta
      exact pow_ne_zero 5 (Real.sqrt_pos.mpr (elliptic_den_pos k theta hk)).ne'
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun theta _ => ellipticBoundary_deriv k theta hk)
    (hc.intervalIntegrable (μ := volume) 0 (Real.pi/2))
  simpa [ellipticBoundary] using hb

/-- The elliptic integral satisfies the complete second-order equation on |k|<1.

The identity `k*(1-k^2)*ellipticK₂ k + (1-3*k^2)*ellipticK₁ k - k*ellipticK k = 0`.

Source: NIST Digital Library of Mathematical Functions, Chapter 19 — complete elliptic integral
differential equation.
-/
theorem ellipticK_ode {k : ℝ} (hk : |k| < 1) :
    k*(1-k^2)*ellipticK₂ k + (1-3*k^2)*ellipticK₁ k - k*ellipticK k = 0 := by
  have h0 := (elliptic_integrand_continuous k hk).intervalIntegrable
    (μ := volume) 0 (Real.pi/2)
  change IntervalIntegrable (ellipticIntegrand k) volume 0 (Real.pi/2) at h0
  have h1 := (ellipticIntegrand₁_continuous k hk).intervalIntegrable
    (μ := volume) 0 (Real.pi/2)
  have h2 := (ellipticIntegrand₂_continuous k hk).intervalIntegrable
    (μ := volume) 0 (Real.pi/2)
  have he : k*(1-k^2)*ellipticK₂ k + (1-3*k^2)*ellipticK₁ k - k*ellipticK k =
      ∫ theta in (0:ℝ)..(Real.pi/2),
        (k*(1-k^2)*ellipticIntegrand₂ k theta +
          (1-3*k^2)*ellipticIntegrand₁ k theta - k*ellipticIntegrand k theta) := by
    rw [intervalIntegral.integral_sub ((h2.const_mul _).add (h1.const_mul _)) (h0.const_mul _),
      intervalIntegral.integral_add (h2.const_mul _) (h1.const_mul _)]
    simp only [intervalIntegral.integral_const_mul]
    rfl
  rw [he]
  simp_rw [elliptic_ode_integrand k _ hk]
  rw [intervalIntegral.integral_const_mul, ellipticBoundary_integral k hk, mul_zero]

end
end PersymmetricExtremals.Operators.SineJacobi
