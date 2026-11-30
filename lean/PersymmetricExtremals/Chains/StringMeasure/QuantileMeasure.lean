import PersymmetricExtremals.Chains.StringMeasure.Quantile

namespace PersymmetricExtremals.Chains.StringMeasure

open Set MeasureTheory ProbabilityTheory

noncomputable section

/-- The Stieltjes measure of the interior quantile. The distribution function
sends the length of a gap to a point at its cumulative probability. -/
def quantileMeasure (μ : Measure ℝ) : Measure ℝ :=
  (volume.map (cdf μ : ℝ → ℝ)).restrict (Ioo 0 1)

theorem quantileMeasure_Ico {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    quantileMeasure μ (Ico u v) = ENNReal.ofReal (quantile μ v - quantile μ u) := by
  have hsub : Ico u v ⊆ Ioo (0 : ℝ) 1 :=
    fun _ hp => ⟨hu.1.trans_le hp.1, hp.2.trans hv.2⟩
  rw [quantileMeasure, Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr hsub,
    Measure.map_apply (cdf_continuous (μ := μ)).measurable measurableSet_Ico,
    cdf_preimage_Ico hu hv, Real.volume_Ico]

theorem quantileMeasure_finite {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {a b : ℝ} (ha : cdf μ a = 0) (hb : cdf μ b = 1) :
    IsFiniteMeasure (quantileMeasure μ) := by
  constructor
  rw [quantileMeasure, Measure.restrict_apply' measurableSet_Ioo, univ_inter,
    Measure.map_apply (cdf_continuous (μ := μ)).measurable measurableSet_Ioo]
  have hsub : (cdf μ : ℝ → ℝ) ⁻¹' Ioo (0 : ℝ) 1 ⊆ Ioo a b := by
    intro x hx
    exact ⟨lt_of_not_ge (fun h => hx.1.not_ge (ha ▸ monotone_cdf μ h)),
      lt_of_not_ge (fun h => hx.2.not_ge (hb ▸ monotone_cdf μ h))⟩
  exact (measure_mono hsub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)

open GroundState

variable (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

instance stringMeasure_isProbability : IsProbabilityMeasure (stringMeasure m hm hc) :=
  stringMeasure_probability m hm hc

instance stringMeasure_nullSingletonClass : NullSingletonClass (stringMeasure m hm hc) := by
  unfold stringMeasure
  infer_instance

/-- The quantile of the density constructed by the ground-state transform. -/
def stringQuantile (p : ℝ) : ℝ := quantile (stringMeasure m hm hc) p

theorem stringCDF_eq_integral (y : ℝ) :
    cdf (stringMeasure m hm hc) y = ∫ z in Iic y, stringDensity m hm hc z := by
  rw [cdf_eq_real, measureReal_def, stringMeasure, withDensity_apply _ measurableSet_Iic,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (stringDensity_nonneg m hm hc))
      (stringDensity_measurable m hm hc).aestronglyMeasurable]

private theorem stringDensity_boundedSupport :
    ∃ a b : ℝ, ∀ y : ℝ, stringDensity m hm hc y ≠ 0 → a < y ∧ y < b := by
  obtain ⟨a, ha⟩ := (stringDensity_compact m hm hc).bddBelow
  obtain ⟨b, hb⟩ := (stringDensity_compact m hm hc).bddAbove
  refine ⟨a-1,b+1,fun y hy => ?_⟩
  have hmem := subset_tsupport (stringDensity m hm hc) hy
  exact ⟨(sub_lt_self _ zero_lt_one).trans_le (ha hmem), (hb hmem).trans_lt (lt_add_one _)⟩

theorem stringCDF_saturated :
    ∃ a b : ℝ, cdf (stringMeasure m hm hc) a = 0 ∧ cdf (stringMeasure m hm hc) b = 1 := by
  obtain ⟨a,b, hab⟩ := stringDensity_boundedSupport m hm hc
  refine ⟨a,b,?_,?_⟩
  · rw [cdf_eq_real, measureReal_def, stringMeasure, withDensity_apply _ measurableSet_Iic]
    have h : (fun y => ENNReal.ofReal (stringDensity m hm hc y)) =ᵐ[volume.restrict (Iic a)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      have hy' : stringDensity m hm hc y = 0 := by
        by_contra hn
        exact (hab y hn).1.not_ge hy
      simp [hy']
    simp [lintegral_congr_ae h]
  · have hzero : stringMeasure m hm hc (Ioi b) = 0 := by
      rw [stringMeasure, withDensity_apply _ measurableSet_Ioi]
      have h : (fun y => ENNReal.ofReal (stringDensity m hm hc y)) =ᵐ[volume.restrict (Ioi b)] 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy' : stringDensity m hm hc y = 0 := by
          by_contra hn
          exact (hab y hn).2.not_ge hy.le
        simp [hy']
      simp [lintegral_congr_ae h]
    have hsum : stringMeasure m hm hc (Iic b) + stringMeasure m hm hc (Ioi b) = 1 := by
      rw [← compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
    have h := congrArg ENNReal.toReal (show stringMeasure m hm hc (Iic b) = 1 by
      simpa only [hzero, add_zero] using hsum)
    simpa only [← ofReal_cdf, ENNReal.toReal_ofReal (cdf_nonneg _ _), ENNReal.toReal_one] using h

end
end PersymmetricExtremals.Chains.StringMeasure
