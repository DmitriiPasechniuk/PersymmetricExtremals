import PersymmetricExtremals.Chains.SineContinuum.Hypergeometric
import PersymmetricExtremals.Chains.SineContinuum.ThetaArticle
import PersymmetricExtremals.Chains.SineContinuum.Wronskian
import PersymmetricExtremals.Chains.SineContinuum.LegendreHilbertBasis

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set
open scoped Interval
noncomputable section

/-- Section 1.1 and display (1.2). -/
def cSin : ℝ :=
  (4 / π) * ∫ p in (0 : ℝ)..1, sqrt (p * (1 - p)) *
    hypergeometricF p ^ 2 * hypergeometricF (1 - p) ^ 2

def sineParameter (t : ℝ) : ℝ := sin (π * t / 2)^2

def sineDensity (t : ℝ) : ℝ :=
  sin (π * t) * hypergeometricF (sineParameter t) * hypergeometricF (1 - sineParameter t)

theorem sineParameter_reflect (t : ℝ) : sineParameter (1 - t) = 1 - sineParameter t := by
  unfold sineParameter
  rw [show π * (1 - t) / 2 = π / 2 - π * t / 2 by ring, sin_pi_div_two_sub]
  linarith [sin_sq_add_cos_sq (π * t / 2)]

theorem sineParameter_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : sineParameter t ∈ Ioo 0 1 := by
  have ht0 : 0 < π * t / 2 := by have := ht.1; positivity
  have ht1 : π * t / 2 < π / 2 := by nlinarith [mul_lt_mul_of_pos_left ht.2 pi_pos]
  have hs : 0 < sin (π * t / 2) := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have hs1 : sin (π * t / 2) < 1 := by
    simpa only [sin_pi_div_two] using sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [pi_pos] : -(π / 2) ≤ π * t / 2) (le_refl (π / 2)) ht1
  exact ⟨sq_pos_of_pos hs, by dsimp [sineParameter]; nlinarith⟩

theorem sineDensity_eq_green {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    sineDensity t = 2 * green t t := by
  rw [green, min_self, max_self, r, l_formula, l_formula]
  have hp := sineParameter_mem ht
  have hpr := sineParameter_mem (reflect_mem ht)
  change sineDensity t =
    2 * ((1 / 2) * ((2 / π) * sqrt (sin (π * t)) * Chains.SineJacobi.ellipticK (sineParameter t)) *
      ((2 / π) * sqrt (sin (π * (1 - t))) * Chains.SineJacobi.ellipticK (sineParameter (1 - t))))
  rw [ellipticK_parameter_eq_F hp.1.le hp.2, ellipticK_parameter_eq_F hpr.1.le hpr.2,
    sineParameter_reflect, show π * (1 - t) = π - π * t by ring, sin_pi_sub]
  have hs : 0 ≤ sin (π * t) := (sin_pos_of_pos_of_lt_pi
    (mul_pos pi_pos ht.1) (by nlinarith [mul_lt_mul_of_pos_left ht.2 pi_pos])).le
  unfold sineDensity
  field_simp [pi_ne_zero]
  rw [sq_sqrt hs]
  ring

theorem hypergeometric_theta_inversion {v : ℝ} (hv : 0 < v) :
    let p := thetaTwo v ^ 4 / thetaThree v ^ 4
    0 < p ∧ p < 1 ∧ 1 - p = thetaFour v ^ 4 / thetaThree v ^ 4 ∧
      hypergeometricF p = thetaThree v ^ 2 ∧
      hypergeometricF (1 - p) = v * hypergeometricF p := by
  let p := thetaTwo v ^ 4 / thetaThree v ^ 4
  obtain ⟨hp, hp₁, hfour, hK, hK'⟩ := theta_nome_inversion hv
  change 0 < p ∧ p < 1 ∧ 1 - p = _ ∧ hypergeometricF p = _ ∧ _
  have he {z : ℝ} (hz : 0 ≤ z) (hz₁ : z < 1) :
      Operators.SineJacobi.ellipticK (sqrt z) = (π / 2) * hypergeometricF z := by
    rw [← Chains.SineJacobi.ellipticK_square, sq_sqrt hz, ellipticK_parameter_eq_F hz hz₁]
  rw [he hp.le hp₁] at hK
  rw [he hp.le hp₁, he (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p < 1)] at hK'
  refine ⟨hp, hp₁, hfour, (mul_left_cancel₀ (by positivity : π / 2 ≠ 0)) hK, ?_⟩
  apply mul_left_cancel₀ (by positivity : π / 2 ≠ 0)
  rw [hK']
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
