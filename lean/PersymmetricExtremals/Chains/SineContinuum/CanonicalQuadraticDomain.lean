import PersymmetricExtremals.Chains.SineContinuum.SpatialConcavity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.MeanInequalities

namespace PersymmetricExtremals.Chains.SineContinuum

open Real MeasureTheory Set Filter
open scoped Interval ENNReal
noncomputable section

/-- The form domain on the canonical interval, with its two finite L² terms. -/
structure CanonicalQuadraticDomain (f : ℝ → ℝ) : Prop where
  locallyAC : ∀ a ∈ Ioo (0:ℝ) 1, ∀ b ∈ Ioo (0:ℝ) 1, AbsolutelyContinuousOnInterval f a b
  weightedDerivative : MemLp (fun p => spatialWeight p*deriv f p) 2 (volume.restrict (Ioo (0:ℝ) 1))
  function : MemLp f 2 (volume.restrict (Ioo (0:ℝ) 1))

/-- The natural quadratic form at the reference shape. -/
def canonicalQuadratic (f : ℝ → ℝ) : ℝ :=
  ∫ p in Ioo (0:ℝ) 1, spatialWeight p^2*(deriv f p)^2+(1/4)*(f p)^2

private theorem weight_sq {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    spatialWeight p^2=p*(1-p) := sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))

private theorem weight_pos {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    0<spatialWeight p := sqrt_pos.2 (mul_pos hp.1 (sub_pos.mpr hp.2))

private def logOdds (p : ℝ) : ℝ := log p-log (1-p)

private theorem logOdds_hasDerivAt {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt logOdds (1/(p*(1-p))) p := by
  have hq : 0<1-p := sub_pos.mpr hp.2
  have h₁ := hasDerivAt_log hp.1.ne'
  have h₂ := (((hasDerivAt_id p).const_sub (1:ℝ)).log hq.ne')
  apply (h₁.sub h₂).congr_deriv
  simp only [id_eq]
  field_simp [hp.1.ne',hq.ne']
  ring

private theorem quadratic_norm_sq_integrable {f : ℝ → ℝ} {μ : Measure ℝ}
    (h : MemLp f 2 μ) : Integrable (fun p => ‖f p‖^2) μ := by
  have he : ENNReal.ofReal (2:ℝ)=2 := by norm_num
  have h' : MemLp f (ENNReal.ofReal 2) μ := he.symm ▸ h
  have H := (integrable_norm_rpow_iff h'.aestronglyMeasurable (by norm_num : ENNReal.ofReal 2≠0)
    ENNReal.ofReal_ne_top).2 h'
  simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤2),rpow_two] using H

/-- Both terms of the printed quadratic integral are integrable on the form domain. -/
theorem canonicalQuadratic_domain_integrable {f : ℝ → ℝ} (hf : CanonicalQuadraticDomain f) :
    IntegrableOn (fun p => spatialWeight p^2*(deriv f p)^2+(1/4)*(f p)^2) (Ioo (0:ℝ) 1) := by
  have hF := quadratic_norm_sq_integrable hf.weightedDerivative
  have hB := quadratic_norm_sq_integrable hf.function
  simp only [Real.norm_eq_abs,sq_abs,mul_pow] at hF hB
  exact hF.add (hB.const_mul (1/4:ℝ))

private theorem canonical_quadratic_distance {f : ℝ → ℝ} (hf : CanonicalQuadraticDomain f)
    {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) (hab : a≤b) :
    |f b-f a| ^2 ≤
      (∫ p in Ioo (0:ℝ) 1, ‖spatialWeight p*deriv f p‖^2)*(logOdds b-logOdds a) := by
  let μ := volume.restrict (Ioc a b)
  let ν := volume.restrict (Ioo (0:ℝ) 1)
  let F (v : ℝ) := spatialWeight v*deriv f v
  let B (v : ℝ) := (spatialWeight v)⁻¹
  let A := ∫ v, ‖F v‖^2 ∂ν
  have hInc : Icc a b ⊆ Ioo (0:ℝ) 1 := fun _ hx => ⟨ha.1.trans_le hx.1,hx.2.trans_lt hb.2⟩
  have hμ : μ≤ν := Measure.restrict_mono (Ioc_subset_Icc_self.trans hInc) le_rfl
  have hF : MemLp F 2 μ := hf.weightedDerivative.mono_measure hμ
  have hA : Integrable (fun v => ‖F v‖^2) ν := quadratic_norm_sq_integrable hf.weightedDerivative
  have hBcont : ContinuousOn B (Icc a b) := by
    have hc : Continuous spatialWeight := continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))
    exact hc.continuousOn.inv₀ (fun v hv => (weight_pos (hInc hv)).ne')
  have hBmeas : AEStronglyMeasurable B μ :=
    (hBcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hBd : Integrable (fun v => ‖B v‖^2) μ :=
    ((hBcont.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hB : MemLp B (ENNReal.ofReal 2) μ := by
    apply (integrable_norm_rpow_iff hBmeas (by norm_num : ENNReal.ofReal 2≠0) ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤2),rpow_two] using hBd
  have hF' : MemLp F (ENNReal.ofReal 2) μ := (show ENNReal.ofReal (2:ℝ)=2 by norm_num).symm ▸ hF
  have hLogCont : ContinuousOn logOdds (Icc a b) := fun v hv =>
    (logOdds_hasDerivAt (hInc hv)).continuousAt.continuousWithinAt
  have hInvInt : IntervalIntegrable (fun v => 1/(v*(1-v))) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
      (fun v hv => (mul_pos (hInc hv).1 (sub_pos.mpr (hInc hv).2)).ne')
  have hLog := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hLogCont
    (fun v hv => logOdds_hasDerivAt (hInc (Ioo_subset_Icc_self hv))) hInvInt
  have hBint : (∫ v, ‖B v‖^2 ∂μ)=logOdds b-logOdds a := by
    rw [← hLog,intervalIntegral.integral_of_le hab]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv' := hInc (Ioc_subset_Icc_self hv)
    unfold B
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos hv').le),inv_pow,weight_sq hv',one_div]
  have hFTC := (hf.locallyAC a ha b hb).integral_deriv_eq_sub
  have hDiff : |f b-f a| ≤ sqrt A*sqrt (logOdds b-logOdds a) := by
    rw [← hFTC,intervalIntegral.integral_of_le hab]
    calc
      _ ≤ ∫ v, |deriv f v| ∂μ := by simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := μ) (deriv f)
      _ = ∫ v, ‖F v‖*‖B v‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        have hP := weight_pos (hInc (Ioc_subset_Icc_self hv))
        unfold F B
        rw [norm_mul,Real.norm_of_nonneg hP.le,Real.norm_of_nonneg (inv_nonneg.mpr hP.le),Real.norm_eq_abs]
        field_simp [hP.ne']
      _ ≤ (∫ v, ‖F v‖^2 ∂μ)^(1/2:ℝ)*(∫ v, ‖B v‖^2 ∂μ)^(1/2:ℝ) := by
        have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ)
          (show (2:ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr (by norm_num)) hF' hB
        simpa only [rpow_two] using h
      _ ≤ _ := by
        rw [← sqrt_eq_rpow,← sqrt_eq_rpow,hBint]
        have h := integral_mono_measure hμ (Eventually.of_forall fun v => sq_nonneg ‖F v‖) hA
        exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (sqrt_nonneg _)
  have hA₀ : 0≤A := integral_nonneg fun _ => sq_nonneg _
  have hB₀ : 0 ≤ logOdds b-logOdds a := by
    rw [← hBint]
    exact integral_nonneg fun v => sq_nonneg ‖B v‖
  have hSquare := pow_le_pow_left₀ (abs_nonneg _) hDiff 2
  rw [mul_pow,sq_sqrt hA₀,sq_sqrt hB₀] at hSquare
  exact hSquare

/-- Every member of the canonical form domain satisfies the printed
  logarithmic endpoint estimate. -/
theorem canonicalQuadratic_domain_log_growth {f : ℝ → ℝ} (hf : CanonicalQuadraticDomain f) :
    ∃ C> (0:ℝ), ∀ p ∈ Ioo (0:ℝ) 1, |f p| ^2≤C*(1+|log (p*(1-p))|) := by
  let A := ∫ p in Ioo (0:ℝ) 1, ‖spatialWeight p*deriv f p‖^2
  let C := 1+2*|f (1/2)| ^2+2*A
  have hA : 0≤A := integral_nonneg fun _ => sq_nonneg _
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro p hp
  have hm : (1/2:ℝ) ∈ Ioo 0 1 := ⟨by norm_num,by norm_num⟩
  have hz : logOdds (1/2)=0 := by norm_num [logOdds]
  have hLog : |logOdds p| ≤|log (p*(1-p))| := by
    have h₁ : log p≤0 := log_nonpos hp.1.le hp.2.le
    have h₂ : log (1-p)≤0 := log_nonpos (sub_nonneg.mpr hp.2.le) (by linarith only [hp.1])
    rw [log_mul hp.1.ne' (sub_pos.mpr hp.2).ne',abs_of_nonpos (add_nonpos h₁ h₂)]
    unfold logOdds
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonpos h₁,abs_of_nonpos h₂]
    ring
  have hd : |f p-f (1/2)| ^2≤A*|log (p*(1-p))| := by
    by_cases h : p≤1/2
    · have H := canonical_quadratic_distance hf hp hm h
      rw [hz,zero_sub,abs_sub_comm] at H
      exact H.trans (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hLog) hA)
    · have H := canonical_quadratic_distance hf hm hp (le_of_not_ge h)
      rw [hz,sub_zero] at H
      exact H.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hLog) hA)
  have hSimple : |f p| ^2≤2*|f (1/2)| ^2+2*|f p-f (1/2)| ^2 := by
    simp only [sq_abs]
    nlinarith only [sq_nonneg (f p-2*f (1/2))]
  have hL := abs_nonneg (log (p*(1-p)))
  calc
    _ ≤ 2*|f (1/2)| ^2+2*|f p-f (1/2)| ^2 := hSimple
    _ ≤ 2*|f (1/2)| ^2+(2*A)*|log (p*(1-p))| := by
      rw [mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by norm_num))
    _ ≤ C*(1+|log (p*(1-p))|) := by
      unfold C
      nlinarith only [hA,hL,sq_nonneg |f (1/2)|,mul_nonneg (sq_nonneg |f (1/2)|) hL]

end
end PersymmetricExtremals.Chains.SineContinuum
