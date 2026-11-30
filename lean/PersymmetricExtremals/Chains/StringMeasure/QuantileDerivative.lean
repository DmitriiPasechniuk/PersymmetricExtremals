import PersymmetricExtremals.Chains.StringMeasure.StringTheta
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

namespace PersymmetricExtremals.Chains.StringMeasure

open Set Filter MeasureTheory ProbabilityTheory GroundState
open scoped Topology ENNReal

noncomputable section

theorem quantile_aemeasurable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    AEMeasurable (quantile μ) unitMeasure :=
  (aemeasurable_restrict_iff_comap_subtype measurableSet_Ioo).2
    (quantile_measurableOnUnit (μ := μ)).aemeasurable

theorem cdf_map_unitMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    μ.map (cdf μ : ℝ → ℝ) = unitMeasure := by
  calc
    _ = (unitMeasure.map (quantile μ)).map (cdf μ : ℝ → ℝ) := by rw [quantile_map_volume]
    _ = unitMeasure.map ((cdf μ : ℝ → ℝ) ∘ quantile μ) :=
      AEMeasurable.map_map_of_aemeasurable cdf_continuous.measurable.aemeasurable quantile_aemeasurable
    _ = unitMeasure.map id := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo]
        with p hp
      exact cdf_quantile hp
    _ = unitMeasure := Measure.map_id

private theorem cdf_strictly_larger_on_right {μ : Measure ℝ} {y d b : ℝ}
    (hd : HasDerivAt (cdf μ : ℝ → ℝ) d y) (hpos : 0 < d) (hb : y < b) :
    cdf μ y < cdf μ b := by
  by_contra! h
  have he : EqOn (cdf μ : ℝ → ℝ) (fun _ => cdf μ y) (Icc y b) := by
    intro z hz
    exact le_antisymm ((monotone_cdf μ hz.2).trans h) (monotone_cdf μ hz.1)
  have hz : y ∈ Icc y b := ⟨le_rfl,hb.le⟩
  have hzero : HasDerivWithinAt (cdf μ : ℝ → ℝ) 0 (Icc y b) y :=
    (hasDerivAt_const y (cdf μ y)).hasDerivWithinAt.congr he (he hz)
  exact hpos.ne' ((hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hb y hz)).symm.trans
    (hzero.derivWithin (uniqueDiffOn_Icc hb y hz)))

theorem quantile_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p d : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt (cdf μ : ℝ → ℝ) d (quantile μ p))
    (hpos : 0 < d) : HasDerivAt (quantile μ) d⁻¹ p := by
  have hUnit : Ioo (0:ℝ) 1 ∈ 𝓝 p := Ioo_mem_nhds hp.1 hp.2
  have hQ : ContinuousAt (quantile μ) p := by
    apply tendsto_order.2
    constructor
    · intro a ha
      have hlt : cdf μ a < p := lt_of_not_ge (fun k =>
        ha.not_ge ((quantile_le_iff hp).2 k))
      filter_upwards [lt_mem_nhds hlt, hUnit] with q hq hqu
      exact lt_of_not_ge (fun k => hq.not_ge ((quantile_le_iff hqu).1 k))
    · intro b hb
      obtain ⟨c,hc,hb'⟩ := exists_between hb
      have hlt := cdf_strictly_larger_on_right hd hpos hc
      rw [cdf_quantile hp] at hlt
      filter_upwards [gt_mem_nhds hlt, hUnit] with q hq hqu
      exact ((quantile_le_iff hqu).2 hq.le).trans_lt hb'
  apply HasDerivAt.of_local_left_inverse hQ hd hpos.ne'
  filter_upwards [hUnit] with q hq
  exact cdf_quantile hq

variable (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

private theorem rho_integrable : Integrable (stringDensity m hm hc) := by
  refine ⟨(stringDensity_measurable m hm hc).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (stringDensity_nonneg m hm hc))).2 ?_⟩
  have h := measure_univ (μ := stringMeasure m hm hc)
  rw [stringMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [h]
  exact ENNReal.one_lt_top

private theorem cdf_primitive_eq (x : ℝ) :
    cdf (stringMeasure m hm hc) x = cdf (stringMeasure m hm hc) 0 +
      ∫ y in (0 : ℝ)..x, stringDensity m hm hc y := by
  let F := cdf (stringMeasure m hm hc)
  let ρ := stringDensity m hm hc
  have hinterval {a b : ℝ} (hab : a ≤ b) : F b = F a + ∫ y in a..b, ρ y := by
    rw [show F b = cdf (stringMeasure m hm hc) b from rfl, stringCDF_eq_integral m hm hc b,
      show F a = cdf (stringMeasure m hm hc) a from rfl, stringCDF_eq_integral m hm hc a,
      intervalIntegral.integral_of_le hab]
    have hset : Iic a ∪ Ioc a b = Iic b := by
      ext t
      simp only [mem_union, mem_Iic, mem_Ioc]
      exact ⟨fun h => h.elim (fun h => h.trans hab) And.right, fun h => by
        by_cases ht : t ≤ a
        · exact Or.inl ht
        · exact Or.inr ⟨lt_of_not_ge ht, h⟩⟩
    rw [← hset, setIntegral_union]
    · exact disjoint_left.2 (fun t ht ha => ha.1.not_ge ht)
    · exact measurableSet_Ioc
    · exact (rho_integrable m hm hc).integrableOn
    · exact (rho_integrable m hm hc).integrableOn
  rcases le_total 0 x with h | h
  · exact hinterval h
  · rw [intervalIntegral.integral_symm]
    linarith [hinterval h]

theorem stringCDF_hasDerivAt_ae :
    ∀ᵐ y : ℝ, HasDerivAt (cdf (stringMeasure m hm hc) : ℝ → ℝ) (stringDensity m hm hc y) y := by
  have h := LocallyIntegrable.ae_hasDerivAt_integral (rho_integrable m hm hc).locallyIntegrable
  filter_upwards [h] with y hy
  have h' := (hy 0).const_add (cdf (stringMeasure m hm hc) 0)
  rw [show (fun z => cdf (stringMeasure m hm hc) 0 +
      ∫ x in (0:ℝ)..z, stringDensity m hm hc x) = (cdf (stringMeasure m hm hc) : ℝ → ℝ)
      from funext fun z => (cdf_primitive_eq m hm hc z).symm] at h'
  exact h'

theorem stringDensity_positive_ae :
    ∀ᵐ y ∂stringMeasure m hm hc, 0 < stringDensity m hm hc y := by
  rw [ae_iff]
  let S := {y : ℝ | ¬ 0 < stringDensity m hm hc y}
  change stringMeasure m hm hc S = 0
  have hS : MeasurableSet S := (measurableSet_lt measurable_const (stringDensity_measurable m hm hc)).compl
  rw [stringMeasure, withDensity_apply _ hS]
  have he : (fun y => ENNReal.ofReal (stringDensity m hm hc y)) =ᵐ[volume.restrict S] 0 := by
    filter_upwards [ae_restrict_mem hS] with y hy
    exact ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hy)
  rw [lintegral_congr_ae he]
  exact lintegral_zero

theorem stringQuantile_derivative_ae :
    ∀ᵐ p ∂unitMeasure, HasDerivAt (stringQuantile m hm hc)
      (stringDensity m hm hc (stringQuantile m hm hc p))⁻¹ p := by
  have hac : stringMeasure m hm hc ≪ volume := withDensity_absolutelyContinuous _ _
  have hμ := quantile_map_volume (μ := stringMeasure m hm hc)
  have hd : ∀ᵐ y ∂unitMeasure.map (quantile (stringMeasure m hm hc)),
      HasDerivAt (cdf (stringMeasure m hm hc) : ℝ → ℝ) (stringDensity m hm hc y) y := by
    rw [hμ]
    exact hac.ae_le (stringCDF_hasDerivAt_ae m hm hc)
  have hp : ∀ᵐ y ∂unitMeasure.map (quantile (stringMeasure m hm hc)), 0 < stringDensity m hm hc y := by
    rw [hμ]
    exact stringDensity_positive_ae m hm hc
  filter_upwards [ae_of_ae_map quantile_aemeasurable hd,
    ae_of_ae_map quantile_aemeasurable hp, ae_restrict_mem measurableSet_Ioo] with p hD hPos hP
  exact quantile_hasDerivAt hP hD hPos

end
end PersymmetricExtremals.Chains.StringMeasure
