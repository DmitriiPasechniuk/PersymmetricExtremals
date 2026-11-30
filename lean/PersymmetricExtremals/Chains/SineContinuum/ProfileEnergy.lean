import PersymmetricExtremals.Chains.SineContinuum.Article
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set
open scoped Interval

noncomputable section

private theorem parameter_derivative (t : ℝ) :
    HasDerivAt sineParameter ((π / 2) * sin (π * t)) t := by
  have h := ((Real.hasDerivAt_sin (π * t / 2)).comp t
    (((hasDerivAt_id t).const_mul π).div_const 2)).pow 2
  change HasDerivAt sineParameter _ t at h
  convert h using 1
  rw [show π * t = 2 * (π * t / 2) by ring, sin_two_mul]
  norm_num [Function.comp_def]
  ring

theorem sineDensity_square_integral :
    (∫ t in (0 : ℝ)..1, sineDensity t^2) = cSin := by
  let g (p : ℝ) := sqrt (p * (1 - p)) * hypergeometricF p ^ 2 * hypergeometricF (1 - p) ^ 2
  have hsin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ sin (π * t) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le ht.1)
      (by nlinarith [mul_le_mul_of_nonneg_left ht.2 pi_pos.le])
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (g := g) (f := sineParameter)
    (f' := fun t => (π / 2) * sin (π * t)) (by unfold sineParameter; fun_prop)
    (fun t _ => parameter_derivative t) (fun t ht => by
      have h := hsin t (Ioo_subset_Icc_self (by simpa using ht))
      positivity)
  have h0 : sineParameter 0 = 0 := by simp [sineParameter]
  have h1 : sineParameter 1 = 1 := by simp [sineParameter, sin_pi_div_two]
  rw [h0, h1] at hs
  change _ = (4 / π) * ∫ p in (0 : ℝ)..1, g p
  rw [← hs, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
  have hp : sineParameter t * (1 - sineParameter t) = (sin (π * t) / 2)^2 := by
    unfold sineParameter
    have he : sin (π * t) = 2 * sin (π * t / 2) * cos (π * t / 2) := by
      conv_lhs => rw [show π * t = 2 * (π * t / 2) by ring, sin_two_mul]
    rw [he]
    linear_combination -(sin (π * t / 2) ^ 2) * sin_sq_add_cos_sq (π * t / 2)
  have hsqrt : sqrt (sineParameter t * (1 - sineParameter t)) = sin (π * t) / 2 := by
    rw [hp, sqrt_sq (div_nonneg (hsin t ht') (show (0 : ℝ) ≤ 2 by norm_num))]
  simp only [Function.comp_apply, g, sineDensity, hsqrt]
  field_simp [pi_ne_zero]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
