import PersymmetricExtremals.Chains.SineContinuum.CuspConstantValues
import PersymmetricExtremals.Chains.SineContinuum.CuspWeightedMoment

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex MeasureTheory
open scoped Real Interval

noncomputable section

theorem cSin_eq_elliptic_energy :
    cSin = (64/π^5)*(∫ p in (0:ℝ)..1,
      Real.sqrt (p*(1-p))*ellipticParameterK p^2*ellipticParameterK (1-p)^2) := by
  unfold cSin
  simp only [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  unfold ellipticParameterK
  field_simp [Real.pi_ne_zero]
  ring

private theorem cSin_eq_unweighted_elliptic :
    cSin = 1/4+(16/π^5)*(∫ p in (0:ℝ)..1, ellipticParameterK p^3*ellipticParameterK (1-p)) := by
  apply Complex.ofReal_injective
  push_cast
  rw [cuspEllipticMoment_unweighted_L,cSin_eq_untwisted_L_two]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem cSin_eq_weighted_elliptic :
    (32/π^5)*(∫ p in (0:ℝ)..1, p*ellipticParameterK p^3*ellipticParameterK (1-p)) = cSin := by
  have h₁ := ellipticMoment_integrable_of_theta (by decide : (1:ℕ)≤1)
    (thetaMoment_integrable (by decide : (1:ℕ)≤1))
  have h₀ := ellipticMoment_integrable_of_theta (by decide : (0:ℕ)≤1)
    (thetaMoment_integrable (by decide : (0:ℕ)≤1))
  simp only [pow_zero,one_mul] at h₀
  simp only [pow_one] at h₁
  have h := cuspEllipticMoment_signed
  have hdiff : (fun p : ℝ => (2*p-1)*ellipticParameterK p^3*ellipticParameterK (1-p)) =
      fun p => 2*(p*ellipticParameterK p^3*ellipticParameterK (1-p)) -
        ellipticParameterK p^3*ellipticParameterK (1-p) := by funext p; ring
  rw [hdiff, intervalIntegral.integral_sub (h₁.const_mul 2) h₀,
    intervalIntegral.integral_const_mul] at h
  rw [cSin_eq_unweighted_elliptic]
  field_simp [Real.pi_ne_zero]
  linear_combination 64*h

theorem elliptic_parameter_moment_identity :
    2*(∫ p in (0:ℝ)..1, Real.sqrt (p*(1-p))*ellipticParameterK p^2*
      ellipticParameterK (1-p)^2) =
      ∫ p in (0:ℝ)..1, p*ellipticParameterK p^3*ellipticParameterK (1-p) := by
  have h := cSin_eq_weighted_elliptic.trans cSin_eq_elliptic_energy
  field_simp [Real.pi_ne_zero] at h
  linarith

end
end PersymmetricExtremals.Chains.SineContinuum
