import PersymmetricExtremals.Chains.StringMeasure.StringTheta

namespace PersymmetricExtremals.Chains.StringMeasure

open Set Filter MeasureTheory ProbabilityTheory GroundState
open scoped Topology ENNReal

noncomputable section

variable (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x)
  (hc : HasCompactSupport m.value)

/-- The plateau at an interior probability is the closed interval between
the left-continuous quantile and its right-hand limit. -/
theorem stringQuantile_plateau {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ b : ℝ, stringQuantile m hm hc p ≤ b ∧
      (cdf (stringMeasure m hm hc) : ℝ → ℝ) ⁻¹' {p} =
        Icc (stringQuantile m hm hc p) b ∧
      Tendsto (stringQuantile m hm hc) (𝓝[>] p) (𝓝 b) := by
  let μ := stringMeasure m hm hc
  let F := (cdf μ : ℝ → ℝ)
  let Y := stringQuantile m hm hc
  let E := F ⁻¹' {p}
  have hF : Continuous F := cdf_continuous
  have hleft : Y p ∈ E := cdf_quantile hp
  obtain ⟨a,d,ha,hd⟩ := stringCDF_saturated m hm hc
  change F a = 0 at ha
  change F d = 1 at hd
  have hsub : E ⊆ Icc a d := by
    intro x hx
    change F x = p at hx
    constructor
    · by_contra! h
      have H := monotone_cdf μ h.le
      change F x ≤ F a at H
      rw [hx, ha] at H
      exact hp.1.not_ge H
    · by_contra! h
      have H := monotone_cdf μ h.le
      change F d ≤ F x at H
      rw [hx, hd] at H
      exact hp.2.not_ge H
  have hclosed : IsClosed E := isClosed_singleton.preimage hF
  have hC : IsCompact E := isCompact_Icc.of_isClosed_subset hclosed hsub
  let b := sSup E
  have hb : b ∈ E := hC.sSup_mem ⟨Y p,hleft⟩
  have hpb : Y p ≤ b := le_csSup hC.bddAbove hleft
  have hFleft : F (Y p) = p := hleft
  have hFright : F b = p := hb
  refine ⟨b,hpb,?_,?_⟩
  · change E = Icc (Y p) b
    ext x
    constructor
    · intro hx
      have hFx : F x = p := hx
      exact ⟨(quantile_le_iff hp).2 hFx.ge,le_csSup hC.bddAbove hx⟩
    · rintro ⟨hxl,hxr⟩
      have hl := monotone_cdf μ hxl
      have hr := monotone_cdf μ hxr
      change F (Y p) ≤ F x at hl
      change F x ≤ F b at hr
      rw [hFleft] at hl
      rw [hFright] at hr
      exact le_antisymm hr hl
  · have hq : ∀ᶠ q in 𝓝[>] p, q ∈ Ioo (0:ℝ) 1 :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hp.1 hp.2)
    apply tendsto_order.2
    constructor
    · intro c hc'
      filter_upwards [hq,self_mem_nhdsWithin] with q hq' hpq
      have hY : b < Y q := by
        by_contra! h
        have hle : q ≤ F b := (quantile_le_iff hq').1 h
        rw [hFright] at hle
        exact (show p < q from hpq).not_ge hle
      exact hc'.trans hY
    · intro c hc'
      obtain ⟨d', hbd, hdc⟩ := exists_between hc'
      have hFd' : p < F d' := by
        have hle : F b ≤ F d' := monotone_cdf μ hbd.le
        rw [hFright] at hle
        apply lt_of_le_of_ne hle
        exact fun he => hbd.not_ge (le_csSup hC.bddAbove (he.symm : d' ∈ E))
      filter_upwards [hq,nhdsWithin_le_nhds (Iio_mem_nhds hFd')] with q hq' hqF
      exact ((quantile_le_iff hq').2 (le_of_lt hqF)).trans_lt hdc

theorem stringQuantile_atom {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ b : ℝ, stringQuantile m hm hc p ≤ b ∧
      Tendsto (stringQuantile m hm hc) (𝓝[>] p) (𝓝 b) ∧
      (quantileMeasure (stringMeasure m hm hc)).real {p} = b-stringQuantile m hm hc p ∧
      (stringTheta m hm hc).real {p} =
        bridgeWeight p^2 / halfMeanDistance m hm hc * (b-stringQuantile m hm hc p) := by
  obtain ⟨b,hb,hF,hlim⟩ := stringQuantile_plateau m hm hc hp
  let ν := quantileMeasure (stringMeasure m hm hc)
  have hν : ν {p} = ENNReal.ofReal (b-stringQuantile m hm hc p) := by
    unfold ν
    rw [quantileMeasure, Measure.restrict_apply (measurableSet_singleton p),
      inter_eq_left.mpr (singleton_subset_iff.2 hp),
      Measure.map_apply cdf_continuous.measurable (measurableSet_singleton p), hF, Real.volume_Icc]
  have hdiv : 0 < halfMeanDistance m hm hc := by
    let := stringQuantileMeasure_finite m hm hc
    rw [← stringWeightedQuantileMass_eq]
    exact ENNReal.toReal_pos (quantileWeight_mass_pos (μ := stringMeasure m hm hc)).ne'
      quantileWeight_mass_finite.ne
  refine ⟨b,hb,hlim,?_ ,?_⟩
  · rw [measureReal_def, hν, ENNReal.toReal_ofReal (sub_nonneg.mpr hb)]
  · rw [measureReal_def, stringTheta_literal_formula, Measure.smul_apply, smul_eq_mul,
      withDensity_apply _ (measurableSet_singleton p)]
    rw [lintegral_singleton, hν, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hdiv.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sub_nonneg.mpr hb)]
    ring

end
end PersymmetricExtremals.Chains.StringMeasure
