import PersymmetricExtremals.Chains.StringMeasure.StringPrimitive

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

noncomputable section

theorem unitMeasure_Iic_value {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    unitMeasure (Iic p) = ENNReal.ofReal p := by
  have hset : Iic p ∩ Ioo (0:ℝ) 1 =ᵐ[(volume:Measure ℝ)] Ioc 0 p := by
    filter_upwards [Measure.ae_ne volume (1:ℝ)] with x hx
    apply propext
    simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_Ioc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,
      fun h => ⟨h.2,h.1,(h.2.trans hp.2).lt_of_ne hx⟩⟩
  rw [unitMeasure,Measure.restrict_apply measurableSet_Iic,measure_congr hset,Real.volume_Ioc,sub_zero]

private theorem unitMeasure_Ioi_value {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    unitMeasure (Ioi p) = ENNReal.ofReal (1-p) := by
  have hset : Ioi p ∩ Ioo (0:ℝ) 1 = Ioo p 1 := by
    ext x
    simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hp.1.trans_lt h.1,h.2⟩⟩
  rw [unitMeasure,Measure.restrict_apply measurableSet_Ioi,hset,Real.volume_Ioo]

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem stringQuantilePrimitive_zero (f : ℝ → ℝ) : stringQuantilePrimitive m hm hc f 0 = 0 := by
  apply setIntegral_measure_zero
  rw [unitMeasure_Iic_value ⟨le_rfl,zero_le_one⟩,ENNReal.ofReal_zero]

theorem stringQuantilePrimitive_at_one (f : ℝ → ℝ) :
    stringQuantilePrimitive m hm hc f 1 = ∫ s, f (stringQuantile m hm hc s) ∂unitMeasure := by
  unfold stringQuantilePrimitive unitMeasure
  rw [Measure.restrict_restrict measurableSet_Iic,
    inter_eq_right.mpr (fun x hx => hx.2.le)]

theorem freeString_primitive_one {τ : ℝ} (hτ : τ ≠ 0) {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) : stringQuantilePrimitive m hm hc f 1 = 0 := by
  obtain ⟨R,hR⟩ := (stringDensity_compact m hm hc).bddAbove
  have hz (x : ℝ) (hx : x > R) : stringDensity m hm hc x = 0 := by
    by_contra hn
    exact hx.not_ge (hR (subset_tsupport _ hn))
  have hμ : stringMeasure m hm hc (Ioi R) = 0 := by
    rw [stringMeasure,withDensity_apply _ measurableSet_Ioi]
    have he : (fun x => ENNReal.ofReal (stringDensity m hm hc x)) =ᵐ[volume.restrict (Ioi R)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp [hz x hx]
    rw [lintegral_congr_ae he]
    exact lintegral_zero
  have hcdf : cdf (stringMeasure m hm hc) R = 1 := by
    have ht := measure_add_measure_compl (μ := stringMeasure m hm hc) (s := Iic R) measurableSet_Iic
    rw [compl_Iic,hμ,add_zero,measure_univ] at ht
    rw [cdf_eq_real,measureReal_def,ht,ENNReal.toReal_one]
  have h := freeString_derivative_cumulative m hm hc hf R
  have hd := (freeString_free_slopes m hm hc hf R).2 hz
  rw [hd,hcdf] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (neg_ne_zero.mpr hτ)

theorem string_pulledBack_integrable {f : ℝ → ℝ} (hf : Continuous f)
    (hB : Bornology.IsBounded (range f)) :
    Integrable (fun q => f (stringQuantile m hm hc q)) unitMeasure := by
  let g (q : ℝ) := f (stringQuantile m hm hc q)
  have hgC : AEStronglyMeasurable g unitMeasure :=
    (hf.measurable.comp_aemeasurable quantile_aemeasurable).aestronglyMeasurable
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 hB
  have hgB (q : ℝ) : ‖g q‖ ≤ M := by
    simpa only [g,Real.norm_eq_abs,Metric.mem_closedBall,Real.dist_eq,sub_zero] using
      hM (mem_range_self (stringQuantile m hm hc q))
  exact memLp_one_iff_integrable.1 (MemLp.of_bound hgC M (Eventually.of_forall hgB))

theorem freeString_pulledBack_integrable {τ : ℝ} {f : ℝ → ℝ} (hf : FreeStringMode m hm hc τ f) :
    Integrable (fun q => f (stringQuantile m hm hc q)) unitMeasure :=
  string_pulledBack_integrable m hm hc hf.differentiable.continuous hf.bounded

theorem freeString_primitive_bound {τ : ℝ} (hτ : τ ≠ 0) {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) {M p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (hM : ∀ y, |f y| ≤ M) :
    |stringQuantilePrimitive m hm hc f p| ≤ M*min p (1-p) := by
  let Y := stringQuantile m hm hc
  let g : ℝ → ℝ := f ∘ Y
  have hgB (q : ℝ) : ‖g q‖ ≤ M := by simpa only [g,Function.comp_apply,Real.norm_eq_abs] using hM (Y q)
  have hgI : Integrable g unitMeasure := freeString_pulledBack_integrable m hm hc hf
  have htotal : (∫ q, g q ∂unitMeasure) = 0 := by
    change (∫ q, f (stringQuantile m hm hc q) ∂unitMeasure) = 0
    rw [← stringQuantilePrimitive_at_one m hm hc f]
    exact freeString_primitive_one m hm hc hτ hf
  have hsum := integral_add_compl (s := Iic p) measurableSet_Iic hgI
  rw [htotal,compl_Iic] at hsum
  have hcom : (∫ q in Iic p, g q ∂unitMeasure) = -(∫ q in Ioi p, g q ∂unitMeasure) :=
    eq_neg_of_add_eq_zero_left hsum
  have hl := norm_setIntegral_le_of_norm_le_const (μ := unitMeasure) (s := Iic p)
    (measure_lt_top unitMeasure _) (fun q _ => hgB q)
  have hr := norm_setIntegral_le_of_norm_le_const (μ := unitMeasure) (s := Ioi p)
    (measure_lt_top unitMeasure _) (fun q _ => hgB q)
  rw [Real.norm_eq_abs,measureReal_def,unitMeasure_Iic_value hp,ENNReal.toReal_ofReal hp.1] at hl
  rw [Real.norm_eq_abs,measureReal_def,unitMeasure_Ioi_value hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)] at hr
  change |∫ q in Iic p, g q ∂unitMeasure| ≤ _
  by_cases h : p ≤ 1-p
  · rw [min_eq_left h]
    exact hl
  · rw [min_eq_right (le_of_not_ge h),hcom,abs_neg]
    exact hr

end
end PersymmetricExtremals.Chains.StringMeasure
