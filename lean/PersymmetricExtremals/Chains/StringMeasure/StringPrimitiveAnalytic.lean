import PersymmetricExtremals.Chains.StringMeasure.StringBridgeReduction

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory Filter Set
open scoped ENNReal Interval

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem stringPrimitive_continuous_of_bounded {f : ℝ → ℝ} (hf : Continuous f)
    (hB : Bornology.IsBounded (range f)) :
    Continuous (stringQuantilePrimitive m hm hc f) := by
  let g (q : ℝ) := f (stringQuantile m hm hc q)
  have hI : Integrable g unitMeasure := string_pulledBack_integrable m hm hc hf hB
  let : NullSingletonClass unitMeasure := by unfold unitMeasure; infer_instance
  have hP (p : ℝ) : stringQuantilePrimitive m hm hc f p = ∫ q in (0:ℝ)..p, g q ∂unitMeasure := by
    have h := intervalIntegral.integral_Iio_sub_Iio' (a := (0:ℝ)) (b := p)
      hI.integrableOn hI.integrableOn
    rw [← integral_Iic_eq_integral_Iio,← integral_Iic_eq_integral_Iio] at h
    change stringQuantilePrimitive m hm hc f p-stringQuantilePrimitive m hm hc f 0 = _ at h
    rwa [stringQuantilePrimitive_zero m hm hc f,sub_zero] at h
  rw [funext hP]
  exact hI.continuous_primitive 0

theorem stringPrimitive_one_of_zero_mean {f : ℝ → ℝ} (hf : Continuous f)
    (hmean : (∫ y, f y ∂stringMeasure m hm hc) = 0) :
    stringQuantilePrimitive m hm hc f 1 = 0 := by
  rw [stringQuantilePrimitive_at_one m hm hc f]
  change (∫ p, f (quantile (stringMeasure m hm hc) p) ∂unitMeasure) = 0
  rw [← integral_map quantile_aemeasurable hf.measurable.aestronglyMeasurable,quantile_map_volume]
  exact hmean

theorem stringPrimitive_bound_of_zero_mean {f : ℝ → ℝ} (hf : Continuous f)
    (hB : Bornology.IsBounded (range f)) (hmean : (∫ y, f y ∂stringMeasure m hm hc) = 0)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    |stringQuantilePrimitive m hm hc f p| ≤ M*min p (1-p) := by
  let g (s : ℝ) := f (stringQuantile m hm hc s)
  have hI : Integrable g unitMeasure := string_pulledBack_integrable m hm hc hf hB
  have hsum := integral_add_compl (s := Iic p) measurableSet_Iic hI
  have hzero : (∫ s, g s ∂unitMeasure) = 0 := by
    change (∫ s, f (stringQuantile m hm hc s) ∂unitMeasure) = 0
    rw [← stringQuantilePrimitive_at_one m hm hc f,
      stringPrimitive_one_of_zero_mean m hm hc hf hmean]
  rw [hzero,compl_Iic] at hsum
  have hRight : (∫ s in Iic p, g s ∂unitMeasure) = -(∫ s in Ioi p, g s ∂unitMeasure) :=
    eq_neg_of_add_eq_zero_left hsum
  have hgB : ∀ s, ‖g s‖ ≤ M := fun s => by
    rw [Real.norm_eq_abs]
    exact hM (stringQuantile m hm hc s)
  have hL := norm_setIntegral_le_of_norm_le_const (μ := unitMeasure) (s := Iic p)
    (measure_lt_top _ _) (fun s _ => hgB s)
  have hR := norm_setIntegral_le_of_norm_le_const (μ := unitMeasure) (s := Ioi p)
    (measure_lt_top _ _) (fun s _ => hgB s)
  have hμL : unitMeasure.real (Iic p) = p := by
    rw [measureReal_def,unitMeasure_Iic_value hp,ENNReal.toReal_ofReal hp.1]
  have hμR : unitMeasure.real (Ioi p) = 1-p := by
    rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,hμL]
  change |(∫ s in Iic p, g s ∂unitMeasure)| ≤ M*min p (1-p)
  rw [mul_min_of_nonneg _ _ ((abs_nonneg _).trans (hM 0))]
  apply le_min
  · simpa only [hμL,Real.norm_eq_abs] using hL
  · rw [hRight,abs_neg]
    simpa only [hμR,Real.norm_eq_abs] using hR

theorem stringPrimitive_div_weight_memLp {f : ℝ → ℝ} (hf : Continuous f)
    (hB : Bornology.IsBounded (range f)) (hmean : (∫ y, f y ∂stringMeasure m hm hc) = 0) :
    MemLp (fun s : UnitPoint => stringQuantilePrimitive m hm hc f s / bridgeWeight s)
      2 (stringThetaUnit m hm hc) := by
  let a := stringQuantilePrimitive m hm hc f
  let w := bridgeWeight
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 hB
  have hMb (y : ℝ) : |f y| ≤ M := by
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hM (mem_range_self y)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hMb 0)
  have hC : Continuous (fun s : UnitPoint => a s/w s) := by
    refine ((stringPrimitive_continuous_of_bounded m hm hc hf hB).comp continuous_subtype_val).div ?_ ?_
    · unfold w bridgeWeight
      fun_prop
    · exact fun s => (bridgeWeight_pos s.property).ne'
  refine MemLp.of_bound hC.aestronglyMeasurable (2*M) (Eventually.of_forall fun s => ?_)
  have hs := s.property
  have hw : 0 < w s := bridgeWeight_pos hs
  have hw₂ : w s^2 = (s:ℝ)*(1-s) :=
    Real.sq_sqrt (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
  have hw₁ : w s ≤ 1 := by
    apply (sq_le_sq₀ hw.le zero_le_one).1
    rw [hw₂]
    nlinarith [sq_nonneg ((s:ℝ)-1/2)]
  have hmin : min (s:ℝ) (1-s) ≤ 2*w s^2 := by
    rw [hw₂]
    rcases le_total (s:ℝ) (1-s) with h | h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg hs.1.le (show 0 ≤ 1-2*(s:ℝ) by linarith)]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2.le) (show 0 ≤ 2*(s:ℝ)-1 by linarith)]
  change ‖a s/w s‖ ≤ 2*M
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hw]
  apply (div_le_iff₀ hw).2
  calc
    _ ≤ M*min (s:ℝ) (1-s) :=
      stringPrimitive_bound_of_zero_mean m hm hc hf hB hmean hMb (Ioo_subset_Icc_self hs)
    _ ≤ M*(2*w s^2) := mul_le_mul_of_nonneg_left hmin hM₀
    _ ≤ 2*M*w s := by
      have h := mul_le_mul_of_nonneg_right hw₁ hw.le
      nlinarith only [mul_le_mul_of_nonneg_left h hM₀]

end
end PersymmetricExtremals.Chains.StringMeasure
