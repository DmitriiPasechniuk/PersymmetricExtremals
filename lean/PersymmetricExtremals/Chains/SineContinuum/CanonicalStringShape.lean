import PersymmetricExtremals.Chains.SineContinuum.CanonicalString
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory
open scoped ENNReal Interval
noncomputable section

/-- The parameter law is Lebesgue measure on the open unit interval. -/
abbrev canonicalParameterMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

theorem canonicalQuantile_cdf {p : ℝ} (hp : p ∈ Ioo 0 1) :
    canonicalStringMeasure.real (Iic (canonicalQuantile p)) = p := by
  rw [measureReal_def, canonicalStringMeasure_eq,
    Measure.map_apply canonicalQuantile_measurable measurableSet_Iic, Measure.restrict_apply
      (canonicalQuantile_measurable measurableSet_Iic)]
  have h : canonicalQuantile ⁻¹' Iic (canonicalQuantile p) ∩ Ioo 0 1 = Ioc 0 p := by
    ext q
    change (canonicalQuantile q ≤ canonicalQuantile p ∧ q ∈ Ioo 0 1) ↔ 0 < q ∧ q ≤ p
    constructor
    · rintro ⟨hq,hmem⟩
      refine ⟨hmem.1, le_of_not_gt (fun hpq => ?_)⟩
      exact (not_lt_of_ge hq) (canonicalQuantile_strictMono hp hmem hpq)
    · rintro ⟨hq0,hqp⟩
      have hmem : q ∈ Ioo 0 1 := ⟨hq0, hqp.trans_lt hp.2⟩
      exact ⟨canonicalQuantile_strictMono.monotoneOn hmem hp hqp, hmem⟩
  rw [h, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hp.1.le]

private theorem canonicalQuantile_sub_logs (p : ℝ) :
    canonicalQuantile p = (log p - log (1-p)) / (2*π) := by
  by_cases hp : p = 0
  · simp [hp, canonicalQuantile]
  by_cases hp₁ : p = 1
  · simp [hp₁, canonicalQuantile]
  rw [canonicalQuantile, log_div hp (sub_ne_zero.mpr (Ne.symm hp₁))]

private theorem reflected_log_intervalIntegrable (p : ℝ) :
    IntervalIntegrable (fun q : ℝ => log (1-q)) volume 0 p := by
  have h := (intervalIntegral.intervalIntegrable_log' (a := 1-p) (b := 1)).comp_sub_left 1 (by simp)
  simpa only [sub_sub_cancel, sub_self] using h.symm

private theorem canonicalQuantile_integrable :
    Integrable canonicalQuantile canonicalParameterMeasure := by
  have h : IntervalIntegrable canonicalQuantile volume 0 1 := by
    rw [show canonicalQuantile = _ from funext canonicalQuantile_sub_logs]
    exact (intervalIntegral.intervalIntegrable_log'.sub (reflected_log_intervalIntegrable 1)).div_const (2*π)
  have h' : IntegrableOn canonicalQuantile (Ioc (0 : ℝ) 1) :=
    h.1
  exact h'.mono_set Ioo_subset_Ioc_self

private theorem canonicalQuantile_integral_zero_to (p : ℝ) :
    (∫ q in (0 : ℝ)..p, canonicalQuantile q) =
      (p * log p + (1-p) * log (1-p)) / (2*π) := by
  simp_rw [canonicalQuantile_sub_logs]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_log' (reflected_log_intervalIntegrable p),
    intervalIntegral.integral_comp_sub_left log 1,
    integral_log, integral_log]
  simp only [log_zero, sub_zero, log_one, mul_zero]
  ring

private theorem canonicalQuantile_positive_difference_integral {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (∫ q, max (canonicalQuantile p - canonicalQuantile q) 0 ∂canonicalParameterMeasure) =
      -log (1-p) / (2*π) := by
  have hEq : (fun q => max (canonicalQuantile p - canonicalQuantile q) 0) =ᵐ[canonicalParameterMeasure]
      (Ioo 0 p).indicator (fun q => canonicalQuantile p - canonicalQuantile q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    by_cases hqp : q < p
    · rw [indicator_of_mem (show q ∈ Ioo 0 p from ⟨hq.1,hqp⟩),
        max_eq_left (sub_nonneg.mpr (canonicalQuantile_strictMono hq hp hqp).le)]
    · have hpq := le_of_not_gt hqp
      rw [indicator_of_notMem (show q ∉ Ioo 0 p from fun h => hqp h.2),
        max_eq_right (sub_nonpos.mpr (canonicalQuantile_strictMono.monotoneOn hp hq hpq))]
  have hsub : Ioo (0 : ℝ) p ⊆ Ioo 0 1 := fun q hq => ⟨hq.1, hq.2.trans hp.2⟩
  rw [integral_congr_ae hEq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr hsub]
  have h₀ : IntegrableOn (fun _ : ℝ => canonicalQuantile p) (Ioo 0 p) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hI : IntegrableOn canonicalQuantile (Ioo (0 : ℝ) 1) volume := canonicalQuantile_integrable
  have h₁ : IntegrableOn canonicalQuantile (Ioo 0 p) volume := hI.mono_set hsub
  rw [integral_sub h₀ h₁, setIntegral_const, measureReal_def, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal hp.1.le, smul_eq_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.1.le,
    canonicalQuantile_integral_zero_to p, canonicalQuantile_sub_logs]
  ring

/-- Half of the mean pairwise separation in the canonical string measure. -/
def canonicalB : ℝ := (1/2) * ∫ z : ℝ × ℝ, |z.1-z.2| ∂canonicalStringMeasure.prod canonicalStringMeasure

private theorem canonicalDifference_integrable :
    Integrable (fun z : ℝ × ℝ => canonicalQuantile z.1 - canonicalQuantile z.2)
      (canonicalParameterMeasure.prod canonicalParameterMeasure) :=
  (canonicalQuantile_integrable.comp_fst _).sub (canonicalQuantile_integrable.comp_snd _)

theorem canonicalB_iterated :
    canonicalB = (1/2) * ∫ y, ∫ z, |y-z| ∂canonicalStringMeasure ∂canonicalStringMeasure := by
  have hMap := Measure.map_prod_map canonicalParameterMeasure canonicalParameterMeasure
    canonicalQuantile_measurable canonicalQuantile_measurable
  unfold canonicalB
  congr 1
  apply integral_prod
  rw [canonicalStringMeasure_eq, hMap]
  exact (integrable_map_measure (by fun_prop)
    (canonicalQuantile_measurable.prodMap canonicalQuantile_measurable).aemeasurable).mpr canonicalDifference_integrable.abs

theorem canonicalB_eq : canonicalB = 1/(2*π) := by
  let ν := canonicalParameterMeasure
  let g := fun z : ℝ × ℝ => canonicalQuantile z.1 - canonicalQuantile z.2
  have hg : Integrable g (ν.prod ν) := canonicalDifference_integrable
  have hzero : (∫ z, g z ∂ν.prod ν) = 0 := by
    have hs := integral_prod_swap (μ := ν) (ν := ν) g
    have he : (fun z : ℝ × ℝ => g z.swap) = fun z => -g z := by
      funext z
      unfold g
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    rw [he, integral_neg] at hs
    linarith
  have hgpos : Integrable (fun z => max (g z) 0) (ν.prod ν) := hg.pos_part
  have hpos : (∫ z, max (g z) 0 ∂ν.prod ν) = 1/(2*π) := by
    rw [integral_prod _ hgpos]
    have he : (fun p => ∫ q, max (g (p,q)) 0 ∂ν) =ᵐ[ν] (fun p => -log (1-p)/(2*π)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      exact canonicalQuantile_positive_difference_integral hp
    rw [integral_congr_ae he]
    change (∫ p in Ioo (0 : ℝ) 1, -log (1-p)/(2*π)) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_div, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left log 1, integral_log]
    simp
  have hMap := Measure.map_prod_map ν ν canonicalQuantile_measurable canonicalQuantile_measurable
  unfold canonicalB
  rw [canonicalStringMeasure_eq, hMap, integral_map (canonicalQuantile_measurable.prodMap canonicalQuantile_measurable).aemeasurable
    (by fun_prop)]
  change (1/2) * (∫ z, |g z| ∂ν.prod ν) = _
  rw [integral_abs_eq_two_mul_integral_posPart_sub_integral hg, hzero]
  change (1/2) * (2 * (∫ z, max (g z) 0 ∂ν.prod ν) - 0) = _
  rw [hpos]
  ring

theorem canonicalQuantile_weight_derivative {p : ℝ} (hp : p ∈ Ioo 0 1) :
    p * (1-p) * deriv canonicalQuantile p = 1/(2*π) := by
  rw [(canonicalQuantile_derivative hp).deriv]
  field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne']

/-- The normalized measure (w^2,dY/b), calculated from the canonical quantile. -/
def canonicalTheta : Measure ℝ :=
  canonicalParameterMeasure.withDensity (fun p =>
    ENNReal.ofReal (p * (1-p) * deriv canonicalQuantile p / canonicalB))

theorem canonicalTheta_eq : canonicalTheta = canonicalParameterMeasure := by
  unfold canonicalTheta
  conv_rhs => rw [← withDensity_one (μ := canonicalParameterMeasure)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  rw [canonicalQuantile_weight_derivative hp, canonicalB_eq, div_self (by positivity : 1/(2*π) ≠ 0),
    ENNReal.ofReal_one]
  rfl

def canonicalH : ℝ := GroundState.coupling canonicalDensity * canonicalVarpi * canonicalB

theorem canonicalH_eq : canonicalH = 1/4 := by
  rw [canonicalH, canonical_coupling, canonicalVarpi_eq, canonicalB_eq]
  field_simp [pi_ne_zero]

end
end PersymmetricExtremals.Chains.SineContinuum
