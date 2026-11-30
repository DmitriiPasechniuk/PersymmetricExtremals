import PersymmetricExtremals.Chains.StringMeasure.StringGreenVariational
import PersymmetricExtremals.Chains.StringMeasure.StringQuantileMass

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval Topology

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

private theorem stringFormDomain_deriv_zero_ends {g : ℝ → ℝ}
    (hg : StringFormDomain m hm hc g)
    {a b : ℝ} (ha : cdf (stringMeasure m hm hc) a = 0)
    (hb : cdf (stringMeasure m hm hc) b = 1) :
    (∀ x < a, deriv g x = 0) ∧ (∀ x > b, deriv g x = 0) := by
  let μ := stringMeasure m hm hc
  constructor
  · intro x hx
    apply HasDerivAt.deriv
    apply (hasDerivAt_const x (g a)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with t ht
    have hPt : cdf μ t = 0 :=
      le_antisymm ((monotone_cdf μ ht.le).trans_eq ha) (cdf_nonneg μ t)
    exact hg.freeEnds t a ht.le (Or.inl ⟨hPt,ha⟩)
  · intro x hx
    apply HasDerivAt.deriv
    apply (hasDerivAt_const x (g b)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have hPt : cdf μ t = 1 :=
      le_antisymm (cdf_le_one μ t) (hb.symm.trans_le (monotone_cdf μ ht.le))
    exact (hg.freeEnds b t ht.le (Or.inr ⟨hb,hPt⟩)).symm

private theorem stringFormDomain_primitive {g : ℝ → ℝ}
    (hg : StringFormDomain m hm hc g) :
    Integrable (deriv g) ∧ ∃ C : ℝ, ∀ z : ℝ, g z = C + ∫ x in Iic z, deriv g x := by
  obtain ⟨a,b,ha,hb⟩ := stringCDF_saturated m hm hc
  obtain ⟨hLeft,hRight⟩ := stringFormDomain_deriv_zero_ends m hm hc hg ha hb
  have hOn : IntegrableOn (deriv g) (Icc a b) :=
    (hg.deriv_memLp.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hInd : (Icc a b).indicator (deriv g) = deriv g := by
    funext x
    by_cases hx : x ∈ Icc a b
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      by_cases hxa : x < a
      · exact (hLeft x hxa).symm
      · exact (hRight x (lt_of_not_ge fun hxb => hx ⟨le_of_not_gt hxa,hxb⟩)).symm
  have hI : Integrable (deriv g) := hInd ▸ hOn.integrable_indicator measurableSet_Icc
  have hZero : (∫ x in Iio a, deriv g x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    exact hLeft x hx
  refine ⟨hI,g a,fun z => ?_⟩
  have he := intervalIntegral.integral_Iio_sub_Iio' (a := a) (b := z)
    hI.integrableOn hI.integrableOn
  rw [hZero,sub_zero,← integral_Iic_eq_integral_Iio,
    (hg.locallyAC a z).integral_deriv_eq_sub] at he
  linarith only [he]

/-- The centered evaluation formula for every test in the free-end form,
with the physical cut at an arbitrary point z. -/
theorem stringMeanZero_cdf_evaluation {g : ℝ → ℝ} (hg : StringMeanZeroDomain m hm hc g)
    (z : ℝ) :
    g z = ∫ x, deriv g x * (cdf (stringMeasure m hm hc) x - (if z < x then 1 else 0)) := by
  obtain ⟨hI,C,hPrimitive⟩ := stringFormDomain_primitive m hm hc hg.1
  have h := probability_primitive_centered (μ := stringMeasure m hm hc) hI C z
  simp_rw [← hPrimitive] at h
  rw [hg.2,sub_zero] at h
  exact h

/-- The physical cut at a non-atomic quantile is the normalized bridge cut
pulled back by the distribution. -/
theorem stringMeanZero_quantile_evaluation {g : ℝ → ℝ}
    (hg : StringMeanZeroDomain m hm hc g) (p : UnitPoint)
    (hp : stringTheta m hm hc {(p:ℝ)} = 0) :
    let P := (cdf (stringMeasure m hm hc) : ℝ → ℝ)
    g (stringQuantile m hm hc p) = ∫ x, deriv g x * bridgeLinearCut p (P x) := by
  intro P
  rw [stringMeanZero_cdf_evaluation m hm hc hg]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have he := lt_cdf_iff_of_theta_atom_zero m hm hc p.property hp x
  change deriv g x * (P x - (if stringQuantile m hm hc p < x then 1 else 0)) =
    deriv g x * (P x - (if (p : ℝ) < P x then 1 else 0))
  by_cases hx : (p : ℝ) < P x
  · rw [ite_eq_left hx, ite_eq_left (he.mp hx)]
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx (he.mpr h))]

/-- The right endpoint of the physical gap at a probability p. At a
non-atomic cut it is equal to the quantile itself. -/
def stringQuantileRight (p : ℝ) : ℝ :=
  sSup ((cdf (stringMeasure m hm hc) : ℝ → ℝ) ⁻¹' {p})

/-- The cut slope in probability coordinates, normalized by the
bridge weight. On a physical gap it is the mean slope of g across the gap. -/
def stringQuantileSlope (g : ℝ → ℝ) (p : UnitPoint) : ℝ :=
  let l := stringQuantile m hm hc p
  let r := stringQuantileRight m hm hc p
  (if l < r then (g r - g l) / (r - l) else deriv g l) / bridgeWeight p

theorem stringQuantileRight_properties (p : UnitPoint) :
    let l := stringQuantile m hm hc p
    let r := stringQuantileRight m hm hc p
    l ≤ r ∧ (cdf (stringMeasure m hm hc) : ℝ → ℝ) ⁻¹' {(p:ℝ)} = Icc l r ∧
      (0 < (stringTheta m hm hc).real {(p:ℝ)} ↔ l < r) := by
  intro l r
  obtain ⟨r',hr,hFiber,_,_,_,hAtom⟩ := stringQuantile_gap_masses m hm hc p
  have hr' : r = r' := by
    change sSup ((cdf (stringMeasure m hm hc) : ℝ → ℝ) ⁻¹' {(p:ℝ)}) = r'
    rw [hFiber, csSup_Icc hr]
  exact ⟨hr'.symm ▸ hr,hr'.symm ▸ hFiber,hr'.symm ▸ hAtom⟩

theorem stringQuantileSlope_of_no_atom (g : ℝ → ℝ) (p : UnitPoint)
    (hp : stringTheta m hm hc {(p:ℝ)} = 0) :
    stringQuantileSlope m hm hc g p = deriv g (stringQuantile m hm hc p) / bridgeWeight p := by
  have h := (stringQuantileRight_properties m hm hc p).2.2
  have hGap : ¬ stringQuantile m hm hc p < stringQuantileRight m hm hc p := by
    intro hLt
    have hPos := h.mpr hLt
    simp only [measureReal_def, hp, ENNReal.toReal_zero, lt_self_iff_false] at hPos
  unfold stringQuantileSlope
  dsimp only
  rw [ite_eq_right hGap]

theorem stringQuantileSlope_of_atom {g : ℝ → ℝ} (hg : StringFormDomain m hm hc g)
    (p : UnitPoint) (hp : 0 < (stringTheta m hm hc).real {(p:ℝ)}) :
    let l := stringQuantile m hm hc p
    let r := stringQuantileRight m hm hc p
    stringQuantileSlope m hm hc g p =
      ((∫ x in Ioo l r, deriv g x) / (r-l)) / bridgeWeight p := by
  intro l r
  have hGap : l < r := (stringQuantileRight_properties m hm hc p).2.2.mp hp
  unfold stringQuantileSlope
  change (if l < r then (g r-g l)/(r-l) else deriv g l)/bridgeWeight p = _
  rw [ite_eq_left hGap, ← (hg.locallyAC l r).integral_deriv_eq_sub,
    intervalIntegral.integral_of_le hGap.le, integral_Ioc_eq_integral_Ioo]

/-- Dividing the probability cut by w gives u, and integrating products of u
against probability Lebesgue measure gives the bridge kernel. -/
theorem stringMeanZero_cut_kernel (p s t : UnitPoint) :
    bridgeLinearCut p s = bridgeWeight s * bridgeTest p s ∧
      (∫ q, bridgeTest q s * bridgeTest q t ∂unitMeasure) = bridgeKernel s t := by
  refine ⟨?_, bridgeKernel_eq_integral s.property t.property⟩
  unfold bridgeLinearCut bridgeTest
  rw [indicator_apply]
  change _ - (if (p:ℝ) < s then 1 else 0) =
    bridgeWeight s * ((_ - (if (p:ℝ) < s then 1 else 0)) / bridgeWeight s)
  exact (mul_div_cancel₀ _ (bridgeWeight_pos s.property).ne').symm

end
end PersymmetricExtremals.Chains.StringMeasure
