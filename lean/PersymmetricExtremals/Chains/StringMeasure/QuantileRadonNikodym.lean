import PersymmetricExtremals.Chains.StringMeasure.QuantileDerivative
import PersymmetricExtremals.Chains.StringMeasure.StringTheta
import Mathlib.Analysis.Calculus.Monotone

namespace PersymmetricExtremals.Chains.StringMeasure

open Set Filter MeasureTheory ProbabilityTheory GroundState IsUnifLocDoublingMeasure
open scoped Topology ENNReal

noncomputable section

private theorem quantileMeasure_ratio_limit {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsFiniteMeasure (quantileMeasure μ)] {p d : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hd : HasDerivAt (quantile μ) d p) :
    Tendsto (fun t => (quantileMeasure μ).real (Icc p t)/(t-p)) (𝓝[>] p) (𝓝 d) := by
  let Y := quantile μ
  let ν := quantileMeasure μ
  let q := fun t : ℝ => t+(t-p)^2
  have hq_cont : Continuous q := by dsimp [q]; fun_prop
  have hq_p : q p = p := by simp [q]
  have hq : Tendsto q (𝓝[>] p) (𝓝[>] p) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hq_lim : Tendsto q (𝓝[>] p) (𝓝 (q p)) := hq_cont.continuousAt.continuousWithinAt
      simpa only [hq_p] using hq_lim
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change p < q t
      dsimp [q]
      linarith [show p<t from ht, sq_nonneg (t-p)]
  have hlow : Tendsto (fun t => (Y t-Y p)/(t-p)) (𝓝[>] p) (𝓝 d) := by
    have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
    simpa only [Y, slope_fun_def_field] using h
  have hu : Tendsto (fun t => (Y (q t)-Y p)/(t-p)) (𝓝[>] p) (𝓝 d) := by
    simpa only [q, one_mul] using
      tendsto_apply_add_mul_sq_div_sub (nhdsGT_le_nhdsNE p) hlow
        (by simpa only [q, one_mul] using hq : Tendsto
          (fun t => t+(1:ℝ)*(t-p)^2) (𝓝[>] p) (𝓝[>] p))
  have ht_unit : ∀ᶠ t in 𝓝[>] p, t ∈ Ioo (0:ℝ) 1 :=
    nhdsWithin_le_nhds (Ioo_mem_nhds hp.1 hp.2)
  have hq_unit := hq.eventually ht_unit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hu ?_ ?_
  · filter_upwards [ht_unit, self_mem_nhdsWithin] with t ht ht'
    have hnonneg : 0 ≤ Y t-Y p :=
      sub_nonneg.mpr ((quantile_strictMonoOn (μ := μ)).monotoneOn hp ht ht'.le)
    have hset : Ico p t ⊆ Icc p t := Ico_subset_Icc_self
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr ht'.le)
    change Y t-Y p ≤ (ν (Icc p t)).toReal
    rw [← ENNReal.toReal_ofReal hnonneg, ← quantileMeasure_Ico hp ht]
    exact ENNReal.toReal_mono (measure_lt_top ν _).ne (measure_mono hset)
  · filter_upwards [hq_unit, self_mem_nhdsWithin] with t hqu ht
    have ht' : p < t := ht
    have hlt : t < q t := by dsimp [q]; linarith [sq_pos_of_pos (sub_pos.mpr ht')]
    have hnonneg : 0 ≤ Y (q t)-Y p :=
      sub_nonneg.mpr ((quantile_strictMonoOn (μ := μ)).monotoneOn hp hqu (ht'.trans hlt).le)
    have hset : Icc p t ⊆ Ico p (q t) := fun _ hy => ⟨hy.1,hy.2.trans_lt hlt⟩
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr ht'.le)
    change (ν (Icc p t)).toReal ≤ Y (q t)-Y p
    rw [← ENNReal.toReal_ofReal hnonneg, ← quantileMeasure_Ico hp hqu]
    exact ENNReal.toReal_mono (measure_lt_top ν _).ne (measure_mono hset)

theorem stringQuantileMeasure_rnDeriv_ae (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) :
    ∀ᵐ p ∂unitMeasure, ((quantileMeasure (stringMeasure m hm hc)).rnDeriv volume p).toReal =
      (stringDensity m hm hc (stringQuantile m hm hc p))⁻¹ := by
  let ν := quantileMeasure (stringMeasure m hm hc)
  let := stringQuantileMeasure_finite m hm hc
  have ha : unitMeasure ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hV := ha.ae_le ((vitaliFamily volume 1).ae_tendsto_rnDeriv ν)
  have hnt := ha.ae_le (Measure.rnDeriv_lt_top ν volume)
  filter_upwards [hV, hnt, stringQuantile_derivative_ae m hm hc,
    ae_restrict_mem measurableSet_Ioo] with p hVp hntp hD hp
  have hv := (ENNReal.tendsto_toReal hntp.ne).comp
    (hVp.comp p.tendsto_Icc_vitaliFamily_right)
  have hv' : Tendsto (fun t => ν.real (Icc p t)/(t-p)) (𝓝[>] p) (𝓝 ((ν.rnDeriv volume p).toReal)) := by
    apply Tendsto.congr' _ hv
    filter_upwards [self_mem_nhdsWithin] with t ht
    change (ν (Icc p t) / volume (Icc p t)).toReal = (ν (Icc p t)).toReal/(t-p)
    rw [ENNReal.toReal_div, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.le)]
  exact tendsto_nhds_unique hv' (quantileMeasure_ratio_limit hp hD)


theorem stringThetaDensity_formula (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) :
    ∀ᵐ p ∂unitMeasure, 0 < stringThetaDensity m hm hc p ∧
      stringDensity m hm hc (stringQuantile m hm hc p) =
        bridgeWeight p^2 / (halfMeanDistance m hm hc * stringThetaDensity m hm hc p) := by
  let ν := quantileMeasure (stringMeasure m hm hc)
  let b := halfMeanDistance m hm hc
  let w := fun p : ℝ => ENNReal.ofReal (bridgeWeight p^2)
  let := stringQuantileMeasure_finite m hm hc
  have hmass := stringWeightedQuantileMass_eq m hm hc
  have hb : 0 < b := by
    rw [show b = _ from hmass.symm]
    exact ENNReal.toReal_pos (quantileWeight_mass_pos (μ := stringMeasure m hm hc)).ne'
      quantileWeight_mass_finite.ne
  have hw : Measurable w := by
    unfold w bridgeWeight
    fun_prop
  have hw_bound (p : ℝ) : w p ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    change ENNReal.ofReal (bridgeWeight p^2) ≤ ENNReal.ofReal 1
    apply ENNReal.ofReal_le_ofReal
    unfold bridgeWeight
    by_cases hp : 0 ≤ p*(1-p)
    · rw [Real.sq_sqrt hp]
      nlinarith [sq_nonneg (p-1/2)]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hp)]
      norm_num
  let : IsFiniteMeasure (ν.withDensity w) := isFiniteMeasure_withDensity (ne_of_lt
    ((lintegral_mono hw_bound).trans_lt (by simp : (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂ν) < ∞)))
  have hmul := Measure.rnDeriv_withDensity_left (μ := ν) (ν := volume) hw.aemeasurable
    (Filter.Eventually.of_forall (fun p => ENNReal.ofReal_ne_top))
  have hscale := Measure.rnDeriv_smul_left_of_ne_top (ν.withDensity w) volume
    (r := (ENNReal.ofReal b)⁻¹) (by simp [ENNReal.ofReal_ne_zero_iff.mpr hb])
  have hρ : ∀ᵐ y ∂unitMeasure.map (quantile (stringMeasure m hm hc)),
      0 < stringDensity m hm hc y := by
    rw [quantile_map_volume]
    exact stringDensity_positive_ae m hm hc
  have ha : unitMeasure ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [ha.ae_le hmul, ha.ae_le hscale, ae_of_ae_map quantile_aemeasurable hρ,
    stringQuantileMeasure_rnDeriv_ae m hm hc, ae_restrict_mem measurableSet_Ioo] with p hmp hsp hp hr hpI
  change _ = _ at hmp hsp
  have hwb : 0 < bridgeWeight p^2 := sq_pos_of_pos
    (Real.sqrt_pos.2 (mul_pos hpI.1 (sub_pos.mpr hpI.2)))
  have htheta : stringThetaDensity m hm hc p =
      b⁻¹ * (bridgeWeight p^2 * (stringDensity m hm hc (stringQuantile m hm hc p))⁻¹) := by
    unfold stringThetaDensity
    rw [stringTheta_literal_formula]
    change (((ENNReal.ofReal b)⁻¹ • ν.withDensity w).rnDeriv volume p).toReal = _
    rw [hsp]
    change (((ENNReal.ofReal b)⁻¹) * (ν.withDensity w).rnDeriv volume p).toReal = _
    rw [hmp, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hb.le, ENNReal.toReal_mul, hr]
    rw [show w p = ENNReal.ofReal (bridgeWeight p^2) by rfl, ENNReal.toReal_ofReal hwb.le]
  rw [htheta]
  refine ⟨mul_pos (inv_pos.mpr hb) (mul_pos hwb (inv_pos.mpr hp)), ?_⟩
  change 0 < stringDensity m hm hc (stringQuantile m hm hc p) at hp
  change _ = bridgeWeight p^2 / (b * (b⁻¹ *
    (bridgeWeight p^2 * (stringDensity m hm hc (stringQuantile m hm hc p))⁻¹)))
  rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  have hwn : bridgeWeight p ≠ 0 := fun h => hwb.ne' (by simp [h])
  field_simp [hwn, hp.ne']


end
end PersymmetricExtremals.Chains.StringMeasure
