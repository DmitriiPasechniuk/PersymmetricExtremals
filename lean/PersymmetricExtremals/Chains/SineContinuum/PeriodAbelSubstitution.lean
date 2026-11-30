import PersymmetricExtremals.Chains.SineContinuum.ProfileAbelObjects
import PersymmetricExtremals.Chains.SineContinuum.PeriodCoordinates
import PersymmetricExtremals.Chains.SineContinuum.LegendreSymmetry

/-! The exact coefficient sum and Abel-coordinate substitution in §6.6. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Polynomial Real Set
open scoped Interval

theorem periodCoefficient_sum (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), periodCoefficient n i = (-1:ℝ)^n := by
  have hOne : legendre n 1 = 1 := by
    rw [legendre, show ((1:ℝ)-1)/2=0 by norm_num, ← coeff_zero_eq_eval_zero, shifted_coeff]
    simp
  have h := periodCoefficient_expansion n 1
  norm_num only [one_pow, mul_one] at h
  rw [legendre_neg n 1, hOne, mul_one] at h
  exact h.symm

theorem periodY_parameter (z : ℝ) : periodY z = 4*(z/2)*(1-z/2) := by
  unfold periodY
  ring

theorem periodX_sqrt {z : ℝ} (hz : z ∈ Ioc 0 1) : sqrt (1-periodY z) = periodX z := by
  rw [show 1-periodY z = periodX z^2 by linarith only [periodY_add_X_sq z],
    sqrt_sq (periodX_nonneg hz)]

theorem profileAbelParameter_periodY {z : ℝ} (hz : z ∈ Ioc 0 1) :
    profileAbelParameter (periodY z) = z/2 := by
  rw [profileAbelParameter, periodX_sqrt hz]
  unfold periodX
  ring

theorem profileAbelPhi_periodY {z : ℝ} (hz : z ∈ Ioc 0 1) :
    profileAbelPhi (periodY z) =
      sqrt (periodY z) * hypergeometricF (z/2)^2 * hypergeometricF (1-z/2)^2 := by
  rw [profileAbelPhi, profileAbelParameter_periodY hz]

private theorem periodY_hasDerivWithinAt (s : Set ℝ) (z : ℝ) :
    HasDerivWithinAt periodY (2*periodX z) s z := by
  have h := ((hasDerivAt_id z).const_mul 2).sub ((hasDerivAt_id z).pow 2)
  apply (show HasDerivAt periodY _ z from h).congr_deriv ?_ |>.hasDerivWithinAt
  simp only [id_eq]
  unfold periodX
  ring

private theorem periodY_strictMonoOn : StrictMonoOn periodY (Icc 0 1) := by
  intro a ha b hb hab
  have hX : periodX b < periodX a := by unfold periodX; linarith
  have h := pow_lt_pow_left₀ hX (sub_nonneg.mpr hb.2 : 0 ≤ 1-b) (by decide : (2:ℕ) ≠ 0)
  linarith only [periodY_add_X_sq a, periodY_add_X_sq b, h]

private theorem periodY_image : periodY '' Ioo 0 1 = Ioo 0 1 := by
  have h : Continuous periodY := by unfold periodY; fun_prop
  rw [h.continuousOn.image_Ioo_of_strictMonoOn zero_le_one periodY_strictMonoOn]
  norm_num [periodY]

theorem periodY_integral_substitution (g : ℝ → ℝ) :
    (∫ v in Ioo (0:ℝ) 1, g v) = ∫ z in Ioo (0:ℝ) 1, (2*periodX z)*g (periodY z) := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun z _ => periodY_hasDerivWithinAt (Ioo 0 1) z)
    (periodY_strictMonoOn.mono Ioo_subset_Icc_self).monotoneOn g
  simpa only [periodY_image, smul_eq_mul] using h

theorem periodY_integrableOn_substitution (g : ℝ → ℝ) :
    IntegrableOn g (Ioo (0:ℝ) 1) ↔
      IntegrableOn (fun z => (2*periodX z)*g (periodY z)) (Ioo (0:ℝ) 1) := by
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun z _ => periodY_hasDerivWithinAt (Ioo 0 1) z)
    (periodY_strictMonoOn.mono Ioo_subset_Icc_self).monotoneOn g
  simpa only [periodY_image, smul_eq_mul] using h

theorem profileXi_period_monomials_of_integrable (h : IntervalIntegrable profileAbelDensity volume 0 1)
    (n : ℕ) :
    π*profileXi n = π^2*profileFrequency n^2 *
      ∑ i ∈ Finset.range (n+1), periodCoefficient n i *
        ∫ v in (0:ℝ)..1, v^i*profileAbelDensity v := by
  have hPow (i : ℕ) : IntervalIntegrable (fun v => v^i*profileAbelDensity v) volume 0 1 :=
    h.continuousOn_mul ((continuous_id.pow i).continuousOn)
  have hSum : (∫ v in (0:ℝ)..1, profileAbelDensity v * legendre n (1-2*v)) =
      ∑ i ∈ Finset.range (n+1), periodCoefficient n i *
        ∫ v in (0:ℝ)..1, v^i*profileAbelDensity v := by
    have he (v : ℝ) : profileAbelDensity v * legendre n (1-2*v) =
        ∑ i ∈ Finset.range (n+1), periodCoefficient n i * (v^i*profileAbelDensity v) := by
      rw [periodCoefficient_expansion, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hPow i).const_mul _)]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [profileXi,hSum]
  ring

end

end PersymmetricExtremals.Chains.SineContinuum
