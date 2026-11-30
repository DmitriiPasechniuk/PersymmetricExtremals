import PersymmetricExtremals.Chains.GroundState.StringDensity
import Mathlib.Probability.CDF

namespace PersymmetricExtremals.Chains.StringMeasure

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma cdf_continuous [NullSingletonClass μ] : Continuous (cdf μ : ℝ → ℝ) := by
  apply continuous_iff_continuousAt.2
  intro x
  have h := (cdf μ).measure_Icc x x
  rw [measure_cdf, Icc_self, measure_singleton] at h
  have hleft : Function.leftLim (cdf μ) x = cdf μ x :=
    le_antisymm ((cdf μ).mono.leftLim_le le_rfl)
      (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.symm))
  apply continuousAt_iff_continuous_left_right.2
  exact ⟨continuousWithinAt_Iio_iff_Iic.mp
    ((cdf μ).mono.continuousWithinAt_Iio_iff_leftLim_eq.mpr hleft), (cdf μ).right_continuous x⟩

/-- The least location at which the cumulative mass reaches the prescribed level. -/
def quantile (μ : Measure ℝ) (p : ℝ) : ℝ := sInf {x | p ≤ cdf μ x}

omit [IsProbabilityMeasure μ] in
private lemma level_nonempty {p : ℝ} (hp : p < 1) :
    {x : ℝ | p ≤ cdf μ x}.Nonempty := by
  obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp)).exists
  exact ⟨x, hx.le⟩

omit [IsProbabilityMeasure μ] in
private lemma level_bddBelow {p : ℝ} (hp : 0 < p) :
    BddBelow {x : ℝ | p ≤ cdf μ x} := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp)).exists
  refine ⟨a, fun x hx => le_of_not_ge (fun h => ?_)⟩
  exact ha.not_ge (hx.trans (monotone_cdf μ h))

theorem quantile_le_iff [NullSingletonClass μ] {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    quantile μ p ≤ x ↔ p ≤ cdf μ x := by
  have hc : IsClosed {y : ℝ | p ≤ cdf μ y} := isClosed_le continuous_const cdf_continuous
  have hmem : quantile μ p ∈ {y : ℝ | p ≤ cdf μ y} :=
    hc.csInf_mem (level_nonempty hp.2) (level_bddBelow hp.1)
  exact ⟨fun hx => hmem.trans (monotone_cdf μ hx), csInf_le (level_bddBelow hp.1)⟩

theorem cdf_quantile [NullSingletonClass μ] {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    cdf μ (quantile μ p) = p := by
  have hge := (quantile_le_iff (μ := μ) hp).mp (le_refl (quantile μ p))
  apply le_antisymm _ hge
  by_contra! hlt
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp.1)).exists
  have hal : a ≤ quantile μ p := by
    by_contra! h
    exact ha.not_ge (hge.trans (monotone_cdf μ h.le))
  obtain ⟨y, hy, heq⟩ := intermediate_value_Icc hal cdf_continuous.continuousOn
    (show p ∈ Icc (cdf μ a) (cdf μ (quantile μ p)) from ⟨ha.le, hge⟩)
  have hym := (quantile_le_iff hp).mpr heq.ge
  exact hlt.ne ((congrArg (cdf μ : ℝ → ℝ) (le_antisymm hym hy.2)).trans heq).symm

theorem quantile_strictMonoOn [NullSingletonClass μ] :
    StrictMonoOn (quantile μ) (Ioo (0 : ℝ) 1) := by
  intro p hp q hq hpq
  by_contra! h
  have hh := monotone_cdf μ h
  rw [cdf_quantile hq, cdf_quantile hp] at hh
  exact hpq.not_ge hh

theorem quantile_measurableOnUnit [NullSingletonClass μ] :
    Measurable (fun p : Ioo (0 : ℝ) 1 => quantile μ p) := by
  apply Monotone.measurable
  intro p q h
  exact (quantile_strictMonoOn (μ := μ)).monotoneOn p.property q.property h

theorem cdf_preimage_Ico [NullSingletonClass μ] {u v : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    (cdf μ : ℝ → ℝ) ⁻¹' Ico u v = Ico (quantile μ u) (quantile μ v) := by
  ext y
  simp only [mem_preimage, mem_Ico, ← quantile_le_iff hu]
  rw [← not_le, ← not_le (a := quantile μ v), quantile_le_iff hv]


/-- Lebesgue probability measure on the open unit interval. -/
def unitMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

instance unitMeasure_probability : IsProbabilityMeasure unitMeasure := by
  constructor
  simp [unitMeasure, Real.volume_Ioo]

theorem quantile_map_volume [NullSingletonClass μ] : unitMeasure.map (quantile μ) = μ := by
  have hm : AEMeasurable (quantile μ) unitMeasure :=
    (aemeasurable_restrict_iff_comap_subtype measurableSet_Ioo).2
      (quantile_measurableOnUnit (μ := μ)).aemeasurable
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iic, unitMeasure,
    Measure.restrict_apply' measurableSet_Ioo, ← ofReal_cdf μ y]
  have hset : quantile μ ⁻¹' Iic y ∩ Ioo (0 : ℝ) 1 = Ioc 0 (cdf μ y) ∩ Ioo 0 1 := by
    ext q
    constructor
    · rintro ⟨hq, hqu⟩
      exact ⟨⟨hqu.1, (quantile_le_iff hqu).mp hq⟩, hqu⟩
    · rintro ⟨hq, hqu⟩
      exact ⟨(quantile_le_iff hqu).mpr hq.2, hqu⟩
  rw [hset]
  have hvol : volume (Ioc 0 (cdf μ y) ∩ Ioo 0 1) = volume (Ioc 0 (cdf μ y)) := by
    apply measure_congr
    have hne : ∀ᵐ q : ℝ ∂volume, q ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with q hq
    apply propext
    refine ⟨fun h => h.1, fun h => ⟨h, h.1, ?_⟩⟩
    exact lt_of_le_of_ne (h.2.trans (cdf_le_one μ y)) hq
  rw [hvol, Real.volume_Ioc, sub_zero]

/-- On the interior probabilities, the quantile is left continuous. -/
theorem quantile_leftContinuous [NullSingletonClass μ] {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (quantile μ) (Ioc 0 p) p := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hh : cdf μ a < p := lt_of_not_ge (fun h => ha.not_ge ((quantile_le_iff hp).2 h))
    filter_upwards [(lt_mem_nhds hh).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with q hq hmem
    have hqi : q ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, hmem.2.trans_lt hp.2⟩
    exact lt_of_not_ge (fun h => hq.not_ge ((quantile_le_iff hqi).1 h))
  · intro b hb
    filter_upwards [eventually_mem_nhdsWithin] with q hq
    have hqi : q ∈ Ioo (0 : ℝ) 1 := ⟨hq.1, hq.2.trans_lt hp.2⟩
    exact ((quantile_strictMonoOn (μ := μ)).monotoneOn hqi hp hq.2).trans_lt hb

end
end PersymmetricExtremals.Chains.StringMeasure
