import PersymmetricExtremals.Chains.StringMeasure.StringStieltjesModes

namespace PersymmetricExtremals.Chains.StringMeasure

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

/-- A function of the cumulative probability pulls back the Stieltjes
integral to the line if it vanishes at the two saturated values. -/
theorem quantileMeasure_integral_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {g : ℝ → ℝ} (hg : Measurable g) (h0 : g 0 = 0) (h1 : g 1 = 0) :
    (∫ s, g s ∂quantileMeasure μ) = ∫ y, g (cdf μ y) := by
  let F := (cdf μ : ℝ → ℝ)
  let U := Ioo (0:ℝ) 1
  have hF : Measurable F := cdf_continuous.measurable
  change (∫ s in U, g s ∂volume.map F) = _
  rw [setIntegral_map measurableSet_Ioo hg.aestronglyMeasurable hF.aemeasurable,
    ← integral_indicator (hF measurableSet_Ioo)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change (F ⁻¹' U).indicator (g ∘ F) y = g (F y)
  by_cases hy : F y ∈ U
  · rw [indicator_of_mem (show y ∈ F ⁻¹' U from hy)]
    rfl
  · rw [indicator_of_notMem (show y ∉ F ⁻¹' U from hy)]
    have h : F y = 0 ∨ F y = 1 := by
      rcases eq_or_lt_of_le (cdf_nonneg μ y) with h | ha
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm (cdf_le_one μ y) (le_of_not_gt fun h => hy ⟨ha,h⟩))
    rcases h with h | h
    · rw [h,h0]
    · rw [h,h1]

theorem ae_no_atoms_unitMeasure (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∀ᵐ p ∂unitMeasure, ν {p} = 0 := by
  have hs : {p : ℝ | 0 < ν {p}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) (fun p => measurableSet_singleton p)
      (fun a b h => disjoint_singleton_left.mpr (by simpa using h))
  let : NullSingletonClass unitMeasure := by unfold unitMeasure; infer_instance
  filter_upwards [hs.ae_notMem unitMeasure] with p hp
  exact le_antisymm (le_of_not_gt hp) zero_le

/-- At a non-atomic cut, the order of a spatial point relative to the
quantile is the order of its cumulative mass relative to the cut. -/
theorem lt_cdf_iff_of_theta_atom_zero (m : Continuum.PackingDensity)
    (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value) {p : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) (h₀ : stringTheta m hm hc {p} = 0) (y : ℝ) :
    p < cdf (GroundState.stringMeasure m hm hc) y ↔ stringQuantile m hm hc p < y := by
  let μ := GroundState.stringMeasure m hm hc
  let F := (cdf μ : ℝ → ℝ)
  let Y := stringQuantile m hm hc
  obtain ⟨r,_,hF,hlim⟩ := stringQuantile_plateau m hm hc hp
  obtain ⟨b,_,hblim,_,hθ⟩ := stringQuantile_atom m hm hc hp
  have hbr : b = r := tendsto_nhds_unique hblim hlim
  have h := hθ
  rw [measureReal_def,h₀,ENNReal.toReal_zero,hbr] at h
  have hw := div_pos (sq_pos_of_pos (bridgeWeight_pos hp)) (string_halfMeanDistance_pos m hm hc)
  have hr : r = Y p := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hw.ne')
  constructor
  · intro h'
    by_contra! hy
    have he := monotone_cdf μ hy
    change cdf μ y ≤ cdf μ (quantile μ p) at he
    rw [cdf_quantile hp] at he
    exact h'.not_ge he
  · intro hy
    have hle := (quantile_le_iff hp).1 hy.le
    apply lt_of_le_of_ne hle
    intro hz
    have hyF : y ∈ F ⁻¹' {p} := hz.symm
    rw [hF,hr] at hyF
    exact hy.not_ge hyF.2

/-- Fubini for integrals of a spatial primitive against the
distribution. This makes the cut kernel appear before quantile transport. -/
theorem probability_primitive_centered {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {g : ℝ → ℝ} (hg : Integrable g)
    (C : ℝ) (z : ℝ) :
    (C + ∫ x in Iic z, g x) -
      (∫ y, (C+∫ x in Iic y, g x) ∂μ) =
      ∫ x, g x*(cdf μ x-(if z < x then 1 else 0)) := by
  let k := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => g p.2)
  have hk : Integrable k (μ.prod volume) := (hg.comp_snd μ).indicator
    (measurableSet_le measurable_snd measurable_fst)
  have hel (y : ℝ) : (∫ x, k (y,x)) = ∫ x in Iic y, g x := by
    rw [← integral_indicator measurableSet_Iic]
    rfl
  have herr (x : ℝ) : (∫ y, k (y,x) ∂μ) = (1-cdf μ x)*g x := by
    have hI : (fun y => k (y,x)) = (Ici x).indicator (fun _ => g x) := rfl
    rw [hI,integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul]
    have hmass : μ.real (Ici x) = 1-cdf μ x := by
      have h1 : μ.real (Iic x) + μ.real (Ioi x) = 1 := by
        rw [← compl_Iic,measureReal_add_measureReal_compl measurableSet_Iic,probReal_univ]
      have h2 : μ.real (Ioi x) = μ.real (Ici x) := congrArg ENNReal.toReal (measure_congr Ioi_ae_eq_Ici)
      rw [← cdf_eq_real,h2] at h1
      linarith
    rw [hmass]
  have hInt : Integrable (fun y => ∫ x in Iic y, g x) μ := by
    simpa only [hel] using hk.integral_prod_left
  rw [integral_add (integrable_const _) hInt,integral_const,probReal_univ,one_smul]
  have hF : (∫ y, (∫ x in Iic y, g x) ∂μ) =
      ∫ x, (1-cdf μ x)*g x := by
    simp_rw [← hel]
    rw [integral_integral_swap (f := fun y x => k (y,x)) hk]
    simp_rw [herr]
  rw [hF,show C + (∫ x in Iic z, g x) - (C+∫ x, (1-cdf μ x)*g x) =
      (∫ x in Iic z, g x)-(∫ x, (1-cdf μ x)*g x) by ring]
  rw [← integral_indicator measurableSet_Iic]
  have hI : Integrable (fun x => (1-cdf μ x)*g x) := by
    apply hg.bdd_mul ((measurable_const.sub cdf_continuous.measurable).aestronglyMeasurable)
    refine Eventually.of_forall fun x => ?_
    change ‖1-cdf μ x‖ ≤ (1:ℝ)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (cdf_le_one μ x))]
    linarith [cdf_nonneg μ x]
  rw [← integral_sub (hg.indicator measurableSet_Iic) hI]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change (Iic z).indicator g x-(1-cdf μ x)*g x = g x*(cdf μ x-(if z<x then 1 else 0))
  by_cases hx : z < x
  · rw [indicator_of_notMem (show x ∉ Iic z from hx.not_ge),ite_eq_left hx]
    ring
  · rw [indicator_of_mem (show x ∈ Iic z from le_of_not_gt hx),ite_eq_right hx]
    ring

end
end PersymmetricExtremals.Chains.StringMeasure
