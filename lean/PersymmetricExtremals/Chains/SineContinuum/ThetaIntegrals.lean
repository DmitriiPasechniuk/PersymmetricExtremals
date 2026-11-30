import PersymmetricExtremals.Chains.SineContinuum.ThetaPeriods
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set MeasureTheory
open scoped Interval

/-- The positive Jacobian of the decreasing elliptic period ratio. -/
def periodJacobian (p : ℝ) : ℝ :=
  1 / (π * p * (1 - p) * hypergeometricF p^2)

private theorem periodRatio_abs_deriv {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    |-1 / (π * p * (1-p) * hypergeometricF p^2)| = periodJacobian p := by
  have hF := hypergeometricF_pos (Ioo_subset_Ico_self hp)
  have hp0 := hp.1
  have hp1 := sub_pos.mpr hp.2
  rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg zero_le_one (by positivity))]
  rfl

private theorem periodRatio_integral (g : ℝ → ℝ) :
    (∫ v in Ioi (0 : ℝ), g v) =
      ∫ p in Ioo (0 : ℝ) 1, periodJacobian p * g (periodRatio p) := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (f := periodRatio)
    (f' := fun p => -1 / (π * p * (1 - p) * hypergeometricF p^2))
    measurableSet_Ioo (fun p hp => (periodRatio_hasDerivAt hp).hasDerivWithinAt)
    periodRatio_strictAntiOn.injOn g
  rw [periodRatio_image] at h
  rw [h]
  exact setIntegral_congr_fun measurableSet_Ioo
    (fun p hp => congrArg (· * g (periodRatio p)) (periodRatio_abs_deriv hp))

private theorem periodRatio_integrableOn {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun p => periodJacobian p * g (periodRatio p)) (Ioo 0 1) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := periodRatio)
    (f' := fun p => -1 / (π * p * (1 - p) * hypergeometricF p^2))
    measurableSet_Ioo (fun p hp => (periodRatio_hasDerivAt hp).hasDerivWithinAt)
    periodRatio_strictAntiOn.injOn g
  rw [periodRatio_image] at h
  exact (h.mp hg).congr_fun
    (fun p hp => congrArg (· * g (periodRatio p)) (periodRatio_abs_deriv hp)) measurableSet_Ioo

/-- Elliptic integral with parameter (p), normalized as in §1.1. -/
def ellipticParameterK (p : ℝ) : ℝ := (π / 2) * hypergeometricF p

def thetaEnergyAt (v : ℝ) : ℝ := v^2 * thetaTwo v^6 * thetaFour v^6

def thetaMomentAt (a : ℕ) (v : ℝ) : ℝ :=
  v * thetaTwo v^(4 + 4*a) * thetaThree v^(4 - 4*a) * thetaFour v^4

private theorem theta_square_from_period {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let v := periodRatio p
    thetaTwo v^2 = sqrt p * hypergeometricF p ∧
    thetaFour v^2 = sqrt (1-p) * hypergeometricF p := by
  let v := periodRatio p
  obtain ⟨h2, h4, h3⟩ := theta_from_periodRatio hp
  have hv : 0 < v := periodRatio_pos hp
  have hquot (x y : ℝ) (hx : x = y^4 / thetaThree v^4) :
      y^2 = sqrt x * hypergeometricF p := by
    have h := congrArg sqrt hx
    rw [sqrt_div (by positivity : 0 ≤ y^4),
      show y^4 = (y^2)^2 by ring,
      show thetaThree v^4 = (thetaThree v^2)^2 by ring,
      sqrt_sq (sq_nonneg y), sqrt_sq (sq_nonneg (thetaThree v))] at h
    rw [h3]
    exact ((eq_div_iff (pow_ne_zero 2 (gaussianTheta_positive 0 hv).ne')).mp h).symm
  exact ⟨hquot _ _ h2, hquot _ _ h4⟩

private theorem thetaEnergy_change {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (4 / π) * (sqrt (p * (1-p)) * hypergeometricF p^2 * hypergeometricF (1-p)^2) =
      4 * (periodJacobian p * thetaEnergyAt (periodRatio p)) := by
  let v := periodRatio p
  let F := hypergeometricF p
  let Fc := hypergeometricF (1-p)
  let w := sqrt (p * (1-p))
  have hF : 0 < F := hypergeometricF_pos (Ioo_subset_Ico_self hp)
  obtain ⟨h2, h4⟩ := theta_square_from_period hp
  have hp0 := hp.1
  have hp1 := sub_pos.mpr hp.2
  have hw : w^2 = p * (1-p) := sq_sqrt (mul_nonneg hp0.le hp1.le)
  have h24 : thetaTwo v^6 * thetaFour v^6 = w^3 * F^6 := by
    rw [show thetaTwo v^6 = (thetaTwo v^2)^3 by ring,
      show thetaFour v^6 = (thetaFour v^2)^3 by ring, h2, h4]
    change (sqrt p * F)^3 * (sqrt (1-p) * F)^3 = _
    have he : sqrt p * sqrt (1-p) = w := (sqrt_mul hp0.le _).symm
    calc
      _ = (sqrt p * sqrt (1-p))^3 * F^6 := by ring
      _ = _ := by rw [he]
  change (4 / π) * (w * F^2 * Fc^2) =
    4 * ((1 / (π * p * (1-p) * F^2)) * (v^2 * thetaTwo v^6 * thetaFour v^6))
  rw [mul_assoc (v^2), h24, show w^3 = w * (p * (1-p)) by rw [pow_succ', hw] ]
  change _ = 4 * ((1 / (π * p * (1-p) * F^2)) *
      ((Fc/F)^2 * (w * (p * (1-p)) * F^6)))
  field_simp [pi_ne_zero, hp0.ne', hp1.ne', hF.ne']

/-- The first identity in (8.1) for the constant defined by (1.2). -/
theorem cSin_eq_thetaIntegral :
    cSin = 4 * (∫ v in Ioi (0 : ℝ), thetaEnergyAt v) := by
  rw [periodRatio_integral, cSin, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hp => thetaEnergy_change hp)

private theorem thetaMoment_change {a : ℕ} (ha : a ≤ 1) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    p^a * ellipticParameterK p^3 * ellipticParameterK (1-p) =
      (π^5 / 16) * (periodJacobian p * thetaMomentAt a (periodRatio p)) := by
  let v := periodRatio p
  let F := hypergeometricF p
  let Fc := hypergeometricF (1-p)
  obtain ⟨h2, h4, h3⟩ := theta_from_periodRatio hp
  have hF : 0 < F := hypergeometricF_pos (Ioo_subset_Ico_self hp)
  have hv : 0 < v := periodRatio_pos hp
  have hθ3 : thetaThree v^4 = F^2 := by
    rw [show thetaThree v^4 = (thetaThree v^2)^2 by ring, ← h3]
  have hθ2 : thetaTwo v^4 = p * F^2 :=
    ((eq_div_iff (pow_ne_zero 4 (gaussianTheta_positive 0 hv).ne')).mp h2).symm.trans
      (congrArg (p * ·) hθ3)
  have hθ4 : thetaFour v^4 = (1-p) * F^2 :=
    ((eq_div_iff (pow_ne_zero 4 (gaussianTheta_positive 0 hv).ne')).mp h4).symm.trans
      (congrArg ((1-p) * ·) hθ3)
  have hi : thetaMomentAt a v = v * p^a * p * (1-p) * F^6 := by
    have halt : a = 0 ∨ a = 1 := by omega
    rcases halt with rfl | rfl
    · norm_num [thetaMomentAt, hθ2, hθ3, hθ4]
      ring
    · norm_num [thetaMomentAt, show thetaTwo v^8 = (thetaTwo v^4)^2 by ring, hθ2, hθ4]
      ring
  change p^a * ((π / 2) * F)^3 * ((π / 2) * Fc) =
    (π^5 / 16) * (periodJacobian p * thetaMomentAt a v)
  rw [hi, periodJacobian]
  change _ = (π^5 / 16) * ((1 / (π * p * (1-p) * F^2)) *
    ((Fc / F) * p^a * p * (1-p) * F^6))
  field_simp [pi_ne_zero, hp.1.ne', (sub_pos.mpr hp.2).ne', hF.ne']
  ring

/-- The second identity in (8.1), for each of the two printed moments. -/
theorem ellipticMoment_eq_thetaIntegral {a : ℕ} (ha : a ≤ 1) :
    (∫ p in (0 : ℝ)..1, p^a * ellipticParameterK p^3 * ellipticParameterK (1-p)) =
      (π^5 / 16) * ∫ v in Ioi (0 : ℝ), thetaMomentAt a v := by
  rw [periodRatio_integral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hp => thetaMoment_change ha hp)

private theorem intervalIntegrable_zero_one_of_integrableOn {g : ℝ → ℝ}
    (h : IntegrableOn g (Ioo 0 1)) : IntervalIntegrable g volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  rwa [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]

theorem cSin_integrand_integrable_of_theta (ht : IntegrableOn thetaEnergyAt (Ioi 0)) :
    IntervalIntegrable
      (fun p => sqrt (p * (1-p)) * hypergeometricF p^2 * hypergeometricF (1-p)^2) volume 0 1 := by
  apply intervalIntegrable_zero_one_of_integrableOn
  exact IntegrableOn.congr_fun ((periodRatio_integrableOn ht).const_mul π) (fun p hp => by
    have h := thetaEnergy_change hp
    field_simp [pi_ne_zero] at h
    simpa only [mul_assoc] using h.symm) measurableSet_Ioo

theorem ellipticMoment_integrable_of_theta {a : ℕ} (ha : a ≤ 1)
    (ht : IntegrableOn (thetaMomentAt a) (Ioi 0)) :
    IntervalIntegrable
      (fun p => p^a * ellipticParameterK p^3 * ellipticParameterK (1-p)) volume 0 1 := by
  apply intervalIntegrable_zero_one_of_integrableOn
  exact IntegrableOn.congr_fun ((periodRatio_integrableOn ht).const_mul (π^5/16))
    (fun p hp => (thetaMoment_change ha hp).symm) measurableSet_Ioo

end

end PersymmetricExtremals.Chains.SineContinuum
