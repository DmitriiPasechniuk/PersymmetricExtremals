import PersymmetricExtremals.Chains.StringMeasure.StringQuadraticPairings
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal Interval Topology InnerProductSpace
noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

local notation "P" => (cdf (stringMeasure m hm hc) : ℝ → ℝ)
local notation "Y" => (stringQuantile m hm hc)
local notation "R" => (stringQuantileRight m hm hc)
local notation "θ" => (stringTheta m hm hc)

/-- The physical primitive of a probability slope pulled back by the distribution. -/
def stringSlopePrimitive (v : UnitPoint → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..x, stringPhysicalSlope m hm hc v t

/-- The centered physical primitive of a probability slope. -/
def stringSlopeReconstruction (v : UnitPoint → ℝ) (x : ℝ) : ℝ :=
  stringSlopePrimitive m hm hc v x - ∫ y, stringSlopePrimitive m hm hc v y ∂stringMeasure m hm hc

private theorem physicalSlope_saturated (v : UnitPoint → ℝ) {x : ℝ} (hx : P x = 0 ∨ P x = 1) :
    stringPhysicalSlope m hm hc v x = 0 := by
  unfold stringPhysicalSlope
  rcases hx with h | h <;> simp [h, bridgeWeight]

private theorem physicalSlope_on_fiber (v : UnitPoint → ℝ) (p : UnitPoint) {x : ℝ}
    (hx : P x = p) : stringPhysicalSlope m hm hc v x = bridgeWeight p * v p := by
  unfold stringPhysicalSlope
  dsimp only
  rw [hx, stringSlopeExtend_apply]

variable {m hm hc}

private theorem physicalSlope_integrable {v : UnitPoint → ℝ} (hv : Measurable v)
    (h2 : MemLp v 2 (stringThetaUnit m hm hc)) :
    MemLp (stringPhysicalSlope m hm hc v) 2 volume ∧
      Integrable (stringPhysicalSlope m hm hc v) volume := by
  have hV := (stringPhysicalSlope_memLp_iff m hm hc hv).2 h2
  refine ⟨hV, ?_⟩
  obtain ⟨a, b, ha, hb⟩ := stringCDF_saturated m hm hc
  have hE : (Icc a b).indicator (stringPhysicalSlope m hm hc v) = stringPhysicalSlope m hm hc v := by
    funext x
    by_cases hx : x ∈ Icc a b
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx]
    symm
    apply physicalSlope_saturated
    by_cases h : x < a
    · left
      exact le_antisymm ((monotone_cdf (stringMeasure m hm hc) h.le).trans_eq ha) (cdf_nonneg _ _)
    · right
      have hx' : b < x := lt_of_not_ge fun hh => hx ⟨le_of_not_gt h, hh⟩
      exact le_antisymm (cdf_le_one _ _) (hb.symm.trans_le (monotone_cdf _ hx'.le))
  rw [← hE, integrable_indicator_iff measurableSet_Icc]
  exact (hV.restrict (Icc a b)).integrable (by norm_num)

private theorem primitive_sub {v : UnitPoint → ℝ}
    (hI : Integrable (stringPhysicalSlope m hm hc v) volume) (x y : ℝ) :
    stringSlopePrimitive m hm hc v y - stringSlopePrimitive m hm hc v x =
      ∫ t in x..y, stringPhysicalSlope m hm hc v t := by
  unfold stringSlopePrimitive
  rw [intervalIntegral.integral_interval_sub_left hI.intervalIntegrable hI.intervalIntegrable]

private theorem reconstruction_sub {v : UnitPoint → ℝ}
    (hI : Integrable (stringPhysicalSlope m hm hc v) volume) (x y : ℝ) :
    stringSlopeReconstruction m hm hc v y - stringSlopeReconstruction m hm hc v x =
      ∫ t in x..y, stringPhysicalSlope m hm hc v t := by
  unfold stringSlopeReconstruction
  rw [← primitive_sub hI x y]
  ring

private theorem fiber_integral {v : UnitPoint → ℝ}
    (hI : Integrable (stringPhysicalSlope m hm hc v) volume) (p : UnitPoint) {x : ℝ}
    (hx : x ∈ Icc (Y p) (R p)) :
    stringSlopeReconstruction m hm hc v x - stringSlopeReconstruction m hm hc v (Y p) =
      (x - Y p) * (bridgeWeight p * v p) := by
  rw [reconstruction_sub hI]
  have hF := (stringQuantileRight_properties m hm hc p).2.1
  have hEq : EqOn (stringPhysicalSlope m hm hc v) (fun _ => bridgeWeight p * v p) (uIcc (Y p) x) := by
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    have htF : t ∈ P ⁻¹' {(p:ℝ)} := by
      rw [hF]
      exact ⟨ht.1, ht.2.trans hx.2⟩
    exact physicalSlope_on_fiber m hm hc v p htF
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul]

theorem stringSlopeReconstruction_continuous {v : UnitPoint → ℝ}
    (hI : Integrable (stringPhysicalSlope m hm hc v) volume) :
    Continuous (stringSlopeReconstruction m hm hc v) := by
  unfold stringSlopeReconstruction stringSlopePrimitive
  exact (intervalIntegral.continuous_primitive (fun _ _ => hI.intervalIntegrable) 0).sub
    continuous_const

private theorem primitive_bound {v : UnitPoint → ℝ}
    (hI : Integrable (stringPhysicalSlope m hm hc v) volume) (x : ℝ) :
    ‖stringSlopePrimitive m hm hc v x‖ ≤ ∫ t, ‖stringPhysicalSlope m hm hc v t‖ := by
  unfold stringSlopePrimitive
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  exact setIntegral_le_integral hI.norm (ae_of_all _ fun _ => norm_nonneg _)

/-- The centered primitive lies in the free-end form domain and has mean zero. -/
theorem stringSlopeReconstruction_domain {v : UnitPoint → ℝ} (hv : Measurable v)
    (h2 : MemLp v 2 (stringThetaUnit m hm hc)) :
    StringMeanZeroDomain m hm hc (stringSlopeReconstruction m hm hc v) ∧
      deriv (stringSlopeReconstruction m hm hc v) =ᵐ[volume] stringPhysicalSlope m hm hc v := by
  obtain ⟨hV, hI⟩ := physicalSlope_integrable hv h2
  let V := stringPhysicalSlope m hm hc v
  let g := stringSlopeReconstruction m hm hc v
  let G := stringSlopePrimitive m hm hc v
  let c := ∫ y, G y ∂stringMeasure m hm hc
  have hgc : Continuous g := stringSlopeReconstruction_continuous hI
  have hGc : Continuous G := by
    unfold G stringSlopePrimitive
    exact intervalIntegral.continuous_primitive (fun _ _ => hI.intervalIntegrable) 0
  have hD : ∀ᵐ x ∂volume, HasDerivAt g (V x) x := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hI.locallyIntegrable] with x hx
    exact (hx 0).sub_const c
  have hDeriv : deriv g =ᵐ[volume] V := by
    filter_upwards [hD] with x hx
    exact hx.deriv
  have hGB : MemLp G 2 (stringMeasure m hm hc) :=
    MemLp.of_bound hGc.aestronglyMeasurable _ (ae_of_all _ fun x => primitive_bound hI x)
  have hGint : Integrable G (stringMeasure m hm hc) := hGB.integrable (by norm_num)
  refine ⟨⟨⟨?_, hV.ae_eq hDeriv.symm, hGB.sub (memLp_const c), ?_⟩, ?_⟩, hDeriv⟩
  · intro x y
    have hAC := (hI.intervalIntegrable (a := x) (b := y)).absolutelyContinuousOnInterval_intervalIntegral
      (c := x) left_mem_uIcc
    have hC : AbsolutelyContinuousOnInterval (fun _ : ℝ => g x) x y :=
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => g x)).contDiffOn.absolutelyContinuousOnInterval
    apply (hC.fun_add hAC).congr
    intro z _
    have he := reconstruction_sub hI x z
    change g x + (∫ t in x..z, V t) = g z
    linarith only [he]
  · intro a b hab hend
    change g a = g b
    have hz : EqOn V (fun _ => 0) (uIcc a b) := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      apply physicalSlope_saturated
      rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left
        exact le_antisymm ((monotone_cdf _ ht.2).trans_eq hb) (cdf_nonneg _ _)
      · right
        exact le_antisymm (cdf_le_one _ _) (ha.symm.trans_le (monotone_cdf _ ht.1))
    have he := reconstruction_sub hI a b
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero] at he
    linarith only [he]
  · change (∫ x, (G x - c) ∂stringMeasure m hm hc) = 0
    rw [integral_sub hGint (integrable_const c), integral_const, probReal_univ, one_smul, sub_self]

/-- The normalized gap slope of the reconstruction is the given slope. -/
theorem stringSlopeReconstruction_slope (φ : BridgeL2 (stringThetaUnit m hm hc)) :
    let v : UnitPoint → ℝ := ⇑φ
    let g := stringSlopeReconstruction m hm hc v
    stringQuantileSlope m hm hc g =ᵐ[stringThetaUnit m hm hc] v := by
  intro v g
  have : IsProbabilityMeasure θ := stringTheta_probability m hm hc
  have hv : Measurable v := (Lp.stronglyMeasurable φ).measurable
  have h2 : MemLp v 2 (stringThetaUnit m hm hc) := Lp.memLp φ
  obtain ⟨hI2, hI⟩ := physicalSlope_integrable hv h2
  obtain ⟨_, hDeriv⟩ := stringSlopeReconstruction_domain hv h2
  let V := stringPhysicalSlope m hm hc v
  let N := {x : ℝ | deriv g x ≠ V x}
  have hN : volume N = 0 := by
    have h := ae_iff.1 hDeriv
    exact h
  let N' := toMeasurable volume N
  have hN' : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  let S : Set UnitPoint := (stringGapAtoms m hm hc)ᶜ ∩ (fun p : UnitPoint => Y p) ⁻¹' N'
  have hSm : MeasurableSet S :=
    (stringGapAtoms_countable m hm hc).measurableSet.compl.inter
      ((quantile_measurableOnUnit (μ := stringMeasure m hm hc)) (measurableSet_toMeasurable _ _))
  have hEmb := stringSlope_measurableEmbedding
  have hImg : MeasurableSet ((Subtype.val : UnitPoint → ℝ) '' S) := hEmb.measurableSet_image.2 hSm
  have hPre : P ⁻¹' ((Subtype.val : UnitPoint → ℝ) '' S) ⊆ N' := by
    rintro y ⟨p, hp, hpy⟩
    have h0 : θ {(p:ℝ)} = 0 := by
      have hpn : p ∉ stringGapAtoms m hm hc := hp.1
      simp only [stringGapAtoms, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hpn
      exact hpn
    have hY := stringQuantile_at_nonatom m hm hc p hpy.symm h0
    have hmem : Y p ∈ N' := hp.2
    rw [hY] at hmem
    exact hmem
  have hθS : stringThetaUnit m hm hc S = 0 := by
    rw [stringThetaUnit, hEmb.comap_apply]
    have hac : θ ≪ quantileMeasure (stringMeasure m hm hc) := by
      rw [stringTheta_literal_formula m hm hc]
      exact (withDensity_absolutelyContinuous _ _).smul_left _
    apply hac
    rw [← (stringQuantile_cdf_pushforwards m hm hc).1,
      Measure.map_apply cdf_continuous.measurable hImg]
    refine le_antisymm ?_ zero_le
    calc _ ≤ volume (P ⁻¹' ((Subtype.val : UnitPoint → ℝ) '' S)) :=
          Measure.le_iff'.1 Measure.restrict_le_self _
      _ ≤ volume N' := measure_mono hPre
      _ = 0 := hN'
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ hθS
  intro p hp
  simp only [mem_ofPred_eq] at hp
  obtain ⟨hle, hF, hAtom⟩ := stringQuantileRight_properties m hm hc p
  by_cases hlt : Y p < R p
  · exfalso
    apply hp
    have hfib := fiber_integral hI p (x := R p) ⟨hle, le_rfl⟩
    unfold stringQuantileSlope
    dsimp only
    simp only [hlt, ↓reduceIte]
    change (g (R p) - g (Y p)) / (R p - Y p) / bridgeWeight p = v p
    rw [hfib, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hlt.ne'),
      mul_div_cancel_left₀ _ (bridgeWeight_pos p.property).ne']
  · refine ⟨?_, ?_⟩
    · intro hA
      exact hlt (hAtom.1 (ENNReal.toReal_pos hA.ne' (measure_ne_top _ _)))
    · show Y p ∈ N'
      apply subset_toMeasurable
      intro hd
      apply hp
      unfold stringQuantileSlope
      dsimp only
      simp only [hlt, ↓reduceIte]
      rw [hd]
      show stringPhysicalSlope m hm hc v (Y p) / bridgeWeight p = v p
      have hPY : P (Y p) = p := cdf_quantile p.property
      rw [physicalSlope_on_fiber m hm hc v p hPY,
        mul_div_cancel_left₀ _ (bridgeWeight_pos p.property).ne']

/-- The reconstruction is affine on every physical gap. -/
theorem stringSlopeReconstruction_affine (φ : BridgeL2 (stringThetaUnit m hm hc)) :
    StringAffineGaps m hm hc (stringSlopeReconstruction m hm hc ⇑φ) := by
  have hv : Measurable (⇑φ : UnitPoint → ℝ) := (Lp.stronglyMeasurable φ).measurable
  obtain ⟨_, hI⟩ := physicalSlope_integrable hv (Lp.memLp φ)
  intro p hlt x hx
  have h1 := fiber_integral hI p hx
  have h2 := fiber_integral hI p (x := R p) ⟨hlt.le, le_rfl⟩
  rw [h2, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hlt.ne')]
  linarith only [h1]

/-- Every vector of `L²(θ)` is the normalized slope of a centered test that is
affine on the gaps. -/
theorem stringQuantileSlope_surjective (φ : BridgeL2 (stringThetaUnit m hm hc)) :
    ∃ g : ℝ → ℝ, ∃ hg : StringMeanZeroDomain m hm hc g,
      StringAffineGaps m hm hc g ∧ stringQuantileSlopeLp m hm hc hg.1 = φ := by
  have hv : Measurable (⇑φ : UnitPoint → ℝ) := (Lp.stronglyMeasurable φ).measurable
  obtain ⟨hg, _⟩ := stringSlopeReconstruction_domain hv (Lp.memLp φ)
  refine ⟨_, hg, stringSlopeReconstruction_affine φ, ?_⟩
  apply Lp.ext
  exact (stringQuantileSlopeLp_coeFn m hm hc hg.1).trans (stringSlopeReconstruction_slope φ)

end
end PersymmetricExtremals.Chains.StringMeasure
