import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelDisplay
import PersymmetricExtremals.Chains.SineContinuum.PeriodCertificateTermMoments

/-! Rational enclosures for the four periods from the truncation and exact moments. -/

namespace PersymmetricExtremals.Chains.SineContinuum

open Filter MeasureTheory Real Set
open scoped Interval

def periodRationalFrequencySq (n : ℕ) : ℚ := ((n:ℚ)+1/2)^2

def periodRationalMomentError (n : ℕ) : ℚ :=
  periodTermsMomentUpper (periodProductErrorTerms n)

def periodRationalLowerFromMoment (n : ℕ) (lower : ℚ) : ℚ :=
  let v := lower-periodRationalMomentError n
  periodRationalFrequencySq n*min (periodRatSqrtLower*v) (periodRatSqrtUpper*v)

def periodRationalUpperFromMoment (n : ℕ) (upper : ℚ) : ℚ :=
  let v := upper+periodRationalMomentError n
  periodRationalFrequencySq n*max (periodRatSqrtLower*v) (periodRatSqrtUpper*v)

private theorem measurable_periodJ (i : ℕ) : Measurable (periodJ i) := by
  induction i with
  | zero =>
    change Measurable (fun z => periodJ 0 z)
    simp_rw [periodJ_zero,periodL]
    fun_prop
  | succ i ih =>
    change Measurable (fun z => periodJ (i+1) z)
    simp_rw [periodJ_succ]
    have hx : Measurable periodX := by unfold periodX; fun_prop
    have hy : Measurable periodY := by unfold periodY; fun_prop
    fun_prop

private theorem measurable_periodWeightProduct (n : ℕ) : Measurable (periodWeightProduct n) := by
  have hF : Measurable hypergeometricF := by
    change Measurable (fun p => hypergeometricF p)
    simp_rw [hypergeometricF_regular_series]
    exact Measurable.tsum fun k => by fun_prop
  have hK : Measurable (fun z => ∑ i ∈ Finset.range (n+1),
      periodCoefficient n i*((i:ℝ)+1/2)*periodJ i z) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_periodJ i))
  have hx : Measurable periodX := by unfold periodX; fun_prop
  change Measurable (fun z : ℝ =>
    sqrt (1-z/2)*hypergeometricF (z/2)^2*(π*hypergeometricF (1-z/2))^2*
      (2*(-1:ℝ)^n-2*periodX z*(∑ i ∈ Finset.range (n+1),
        periodCoefficient n i*((i:ℝ)+1/2)*periodJ i z)))
  fun_prop

private theorem period_weighted_pointwise_error {z : ℝ} (hz : z ∈ Ioo 0 1) (n : ℕ) :
    |sqrt z*periodWeightProduct n z-sqrt z*periodWeightProductTruncated n z| ≤
      sqrt z*periodWeightProductError n z := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (periodWeightProduct_error ⟨hz.1,hz.2.le⟩ n) (sqrt_nonneg _)

private theorem profileXi_integral_error_bounds (n : ℕ) {lower upper : ℚ}
    (hG : (lower:ℝ) ≤ (∫ z in Ioo (0:ℝ) 1, sqrt z*periodWeightProductTruncated n z) ∧
      (∫ z in Ioo (0:ℝ) 1, sqrt z*periodWeightProductTruncated n z) ≤ (upper:ℝ)) :
    ((lower-periodRationalMomentError n:ℚ):ℝ) ≤
      (∫ z in Ioo (0:ℝ) 1, sqrt z*periodWeightProduct n z) ∧
    (∫ z in Ioo (0:ℝ) 1, sqrt z*periodWeightProduct n z) ≤
      ((upper+periodRationalMomentError n:ℚ):ℝ) := by
  let F (z : ℝ) := sqrt z*periodWeightProduct n z
  let G (z : ℝ) := sqrt z*periodWeightProductTruncated n z
  let E (z : ℝ) := sqrt z*periodWeightProductError n z
  have hg : IntegrableOn G (Ioo 0 1) := by
    simpa only [G,periodTruncatedProductTerms_polynomial,periodRatWeightProduct_eval] using
      periodTerms_weighted_integrable (periodTruncatedProductTerms n)
  have he : IntegrableOn E (Ioo 0 1) := by
    simpa only [E,periodProductErrorTerms_polynomial,periodRatWeightProductError_eval] using
      periodTerms_weighted_integrable (periodProductErrorTerms n)
  have hF : IntegrableOn F (Ioo 0 1) := by
    have hm : Measurable F := continuous_sqrt.measurable.mul (measurable_periodWeightProduct n)
    apply (hg.norm.add he).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with z hz
    change ‖F z‖ ≤ ‖G z‖ + E z
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    have hp : |F z-G z| ≤ E z := period_weighted_pointwise_error hz n
    calc
      _ = |G z+(F z-G z)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl hp)
  have hLow : (∫ z in Ioo (0:ℝ) 1, G z) - (∫ z in Ioo (0:ℝ) 1, E z) ≤
      ∫ z in Ioo (0:ℝ) 1, F z := by
    rw [← integral_sub hg he]
    apply setIntegral_mono_on (hg.sub he) hF measurableSet_Ioo
    intro z hz
    have hp : |F z-G z| ≤ E z := period_weighted_pointwise_error hz n
    change G z-E z ≤ F z
    linarith only [(abs_le.mp hp).1]
  have hUp : (∫ z in Ioo (0:ℝ) 1, F z) ≤
      (∫ z in Ioo (0:ℝ) 1, G z) + ∫ z in Ioo (0:ℝ) 1, E z := by
    rw [← integral_add hg he]
    apply setIntegral_mono_on hF (hg.add he) measurableSet_Ioo
    intro z hz
    have hp : |F z-G z| ≤ E z := period_weighted_pointwise_error hz n
    change F z ≤ G z+E z
    linarith only [(abs_le.mp hp).2]
  have hE : (∫ z in Ioo (0:ℝ) 1, E z) ≤ (periodRationalMomentError n:ℝ) := by
    simpa only [E,periodProductErrorTerms_polynomial,periodRatWeightProductError_eval,periodRationalMomentError] using
      (periodTerms_weighted_moment_bounds (periodProductErrorTerms n)).2
  change _ ≤ (∫ z in Ioo (0:ℝ) 1, F z) ∧ (∫ z in Ioo (0:ℝ) 1, F z) ≤ _
  push_cast
  exact ⟨(sub_le_sub hG.1 hE).trans hLow, hUp.trans (add_le_add hG.2 hE)⟩

theorem profileXi_rational_period_bounds_of_moments (n : ℕ) {lower upper : ℚ}
    (hG : (lower:ℝ) ≤ (∫ z in Ioo (0:ℝ) 1, sqrt z*periodWeightProductTruncated n z) ∧
      (∫ z in Ioo (0:ℝ) 1, sqrt z*periodWeightProductTruncated n z) ≤ (upper:ℝ)) :
    (periodRationalLowerFromMoment n lower:ℝ) ≤ π*profileXi n ∧
      π*profileXi n ≤ (periodRationalUpperFromMoment n upper:ℝ) := by
  have hD : π*profileXi n = profileFrequency n^2 *
      (sqrt 2*(∫ z in Ioo (0:ℝ) 1, sqrt z*periodWeightProduct n z)) := by
    rw [profileXi_display_6_14 n,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    have hE : (∫ z in Ioo (0:ℝ) 1, sqrt z*sqrt (1-z/2)*hypergeometricF (z/2)^2*
        (π*hypergeometricF (1-z/2))^2 *
          (2*(-1:ℝ)^n-2*periodX z*(∑ i ∈ Finset.range (n+1),
            periodCoefficient n i*((i:ℝ)+1/2)*periodJ i z))) =
      ∫ z in Ioo (0:ℝ) 1, sqrt z*periodWeightProduct n z := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro z _
      change sqrt z*sqrt (1-z/2)*hypergeometricF (z/2)^2*
        (π*hypergeometricF (1-z/2))^2*periodBracket n z =
          sqrt z*periodWeightProduct n z
      unfold periodWeightProduct
      ring
    rw [hE]
    ring
  rw [hD]
  obtain ⟨hL,hU⟩ := profileXi_integral_error_bounds n hG
  obtain ⟨hlo,hhi⟩ := period_sqrt_two_mul_bounds hL hU
  unfold periodRationalLowerFromMoment periodRationalUpperFromMoment periodRationalFrequencySq profileFrequency
  push_cast at hlo hhi ⊢
  exact ⟨mul_le_mul_of_nonneg_left hlo (sq_nonneg _),mul_le_mul_of_nonneg_left hhi (sq_nonneg _)⟩

end PersymmetricExtremals.Chains.SineContinuum
