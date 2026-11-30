import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelMoments

/-! The normalized four-integral display (6.14) from the Abel moments. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set
open scoped Interval

private def abelAdjointMoment (i : ℕ) (v : ℝ) : ℝ :=
  profileAbelPhi v *
    (1/sqrt (1-v)-((i:ℝ)+1/2)*(∫ s in Ioo v 1, s^((i:ℝ)-1/2)/sqrt (s-v)))

private theorem abelAdjointMoment_integrable (i : ℕ) :
    IntegrableOn (abelAdjointMoment i) (Ioo (0:ℝ) 1) := by
  have hFirst : IntegrableOn (fun v => profileAbelPhi v*(sqrt (1-v))⁻¹) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((intervalIntegrable_inv_sqrt_sub zero_le_one).continuousOn_mul (by
        rw [uIcc_of_le zero_le_one]
        exact profileAbelPhi_continuousOn))
  have hSecond := (periodAbel_adjoint_fubini i).1.const_mul ((i:ℝ)+1/2)
  refine (hFirst.sub hSecond).congr ?_
  apply Filter.Eventually.of_forall
  intro v
  unfold abelAdjointMoment
  rw [Pi.sub_apply,one_div]
  ring

private def abelDisplayedMoment (i : ℕ) (z : ℝ) : ℝ :=
  profileAbelPhi (periodY z)*(2-2*periodX z*((i:ℝ)+1/2)*periodJ i z)

private theorem abelDisplayedMoment_eq (i : ℕ) {z : ℝ} (hz : z ∈ Ioo 0 1) :
    (2*periodX z)*abelAdjointMoment i (periodY z) = abelDisplayedMoment i z := by
  have hz' : z ∈ Ioc 0 1 := ⟨hz.1,hz.2.le⟩
  have hx : periodX z ≠ 0 := (sub_pos.mpr hz.2).ne'
  unfold abelAdjointMoment abelDisplayedMoment
  rw [periodX_sqrt hz', periodJ_integral hz' i]
  field_simp [hx]

private theorem abelDisplayedMoment_integrable (i : ℕ) :
    IntegrableOn (abelDisplayedMoment i) (Ioo (0:ℝ) 1) := by
  apply ((periodY_integrableOn_substitution (abelAdjointMoment i)).1
    (abelAdjointMoment_integrable i)).congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with z hz
  exact abelDisplayedMoment_eq i hz

private theorem periodY_sqrt {z : ℝ} (hz : z ∈ Ioo 0 1) :
    sqrt (periodY z) = sqrt 2*sqrt z*sqrt (1-z/2) := by
  rw [show periodY z=2*z*(1-z/2) by unfold periodY; ring,
    sqrt_mul (mul_nonneg (by norm_num) hz.1.le), sqrt_mul (by norm_num : (0:ℝ)≤2)]

private theorem abelDisplayedMoment_sum (n : ℕ) (z : ℝ) :
    (∑ i ∈ Finset.range (n+1), periodCoefficient n i*abelDisplayedMoment i z) =
      profileAbelPhi (periodY z) *
        (2*(-1:ℝ)^n-2*periodX z*(∑ i ∈ Finset.range (n+1),
          periodCoefficient n i*((i:ℝ)+1/2)*periodJ i z)) := by
  unfold abelDisplayedMoment
  simp_rw [show ∀ i : ℕ, periodCoefficient n i *
    (profileAbelPhi (periodY z) * (2 - 2 * periodX z * ((i:ℝ)+1/2) * periodJ i z)) =
    profileAbelPhi (periodY z)*(2*periodCoefficient n i-
      (2*periodX z)*(periodCoefficient n i*((i:ℝ)+1/2)*periodJ i z)) from fun i => by ring,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, periodCoefficient_sum]

theorem profileXi_display_6_14 (n : ℕ) :
    π*profileXi n =
      sqrt 2*profileFrequency n^2 *
        ∫ z in (0:ℝ)..1, sqrt z*sqrt (1-z/2)*hypergeometricF (z/2)^2*
          (π*hypergeometricF (1-z/2))^2 *
            (2*(-1:ℝ)^n-2*periodX z*(∑ i ∈ Finset.range (n+1),
              periodCoefficient n i*((i:ℝ)+1/2)*periodJ i z)) := by
  have hM (i : ℕ) :
      (∫ s in (0:ℝ)..1, s^i*profileAbelDensity s) =
        ∫ z in Ioo (0:ℝ) 1, abelDisplayedMoment i z := by
    rw [profileAbelDensity_adjoint_moment]
    change (∫ v in Ioo (0:ℝ) 1, abelAdjointMoment i v) = _
    rw [periodY_integral_substitution]
    exact setIntegral_congr_fun measurableSet_Ioo fun z hz => abelDisplayedMoment_eq i hz
  rw [profileXi_period_monomials, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp_rw [hM, ← integral_const_mul]
  change (π^2*profileFrequency n^2) *
      (∑ i ∈ Finset.range (n+1), ∫ z in Ioo (0:ℝ) 1, periodCoefficient n i*abelDisplayedMoment i z) = _
  rw [← integral_finsetSum _ (fun i _ => (abelDisplayedMoment_integrable i).const_mul _),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  change π^2*profileFrequency n^2 *
      (∑ i ∈ Finset.range (n+1), periodCoefficient n i*abelDisplayedMoment i z) = _
  rw [abelDisplayedMoment_sum n z, profileAbelPhi_periodY ⟨hz.1,hz.2.le⟩, periodY_sqrt hz]
  ring

end

end PersymmetricExtremals.Chains.SineContinuum
