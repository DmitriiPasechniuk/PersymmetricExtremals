import PersymmetricExtremals.Chains.StringMeasure.StringGreenSlopeIntegral
import PersymmetricExtremals.Chains.StringMeasure.QuantilePhysicalIntegral

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Interval Topology

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem stringExpGreenSlope_memLp (z : ℝ) (r : ℝ≥0∞) :
    MemLp (stringExpGreenSlope m hm hc z) r volume := by
  let D := stringExpGreenSlope m hm hc z
  let L := stringExpGreenLeftSlope m hm hc z
  let R := stringExpGreenRightSlope m hm hc z
  have h₁ := locallyAC_continuous (stringExpSolution_ode m hm hc 1 (by norm_num)).2.2
  have h₂ := locallyAC_continuous (stringExpSolution_ode m hm hc (-1) (by norm_num)).2.2
  have hLc : Continuous L := continuous_const.mul h₁
  have hRc : Continuous R := continuous_const.mul h₂
  have hM : Measurable D := hLc.measurable.ite measurableSet_Iic hRc.measurable
  obtain ⟨A,B,_,_,hL,hR⟩ := stringExpGreen_free_ends m hm hc z
  have hD (y : ℝ) (hy : y ∉ Icc A B) : D y = 0 := by
    by_contra h
    exact hy ⟨le_of_not_gt fun hv => h (hL _ hv.le).2,le_of_not_gt fun hv => h (hR _ hv.le).2⟩
  obtain ⟨M,hB⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1
    (((isCompact_Icc (a := A) (b := B)).image hLc).isBounded.union
      ((isCompact_Icc (a := A) (b := B)).image hRc).isBounded)
  have hDnorm : ∀ᵐ y ∂volume.restrict (Icc A B), ‖D y‖ ≤ M := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    have h : D y ∈ (L '' Icc A B) ∪ (R '' Icc A B) := by
      change (if y ≤ z then L y else R y) ∈ _
      split_ifs
      · exact Or.inl (mem_image_of_mem L hy)
      · exact Or.inr (mem_image_of_mem R hy)
    simpa only [Real.norm_eq_abs,Metric.mem_closedBall,Real.dist_eq,sub_zero] using hB h
  have hI : MemLp D r (volume.restrict (Icc A B)) :=
    MemLp.of_bound hM.aestronglyMeasurable M hDnorm
  have hE : (Icc A B).indicator D = D := indicator_eq_self.2 (fun y hy => by
    by_contra hn
    exact hy (hD y hn))
  change MemLp D r volume
  rw [← hE,memLp_indicator_iff_restrict measurableSet_Icc]
  exact hI

theorem stringExpGreenSlope_integrable (z : ℝ) :
    Integrable (stringExpGreenSlope m hm hc z) :=
  memLp_one_iff_integrable.1 (stringExpGreenSlope_memLp m hm hc z 1)

/-- The pointwise Green function is recovered by integrating its selected
one-sided slope. Its value is continuous at the source. -/
theorem stringExpGreen_is_primitive (z : ℝ) :
    ∃ C : ℝ, ∀ y : ℝ, stringExpGreen m hm hc y z =
      C+∫ x in Iic y, stringExpGreenSlope m hm hc z x := by
  let D := stringExpGreenSlope m hm hc z
  let L := stringExpGreenLeftSlope m hm hc z
  let R := stringExpGreenRightSlope m hm hc z
  let G (y : ℝ) := stringExpGreen m hm hc y z
  let fL (y : ℝ) := (stringExpSolution m hm hc (-1) z/2)*stringExpSolution m hm hc 1 y
  let fR (y : ℝ) := (stringExpSolution m hm hc 1 z/2)*stringExpSolution m hm hc (-1) y
  obtain ⟨A,_,hA,_,hL,_⟩ := stringExpGreen_free_ends m hm hc z
  have hFl (y : ℝ) (hy : y ≤ z) : G y = fL y := by
    unfold G stringExpGreen fL
    rw [min_eq_left hy,max_eq_right hy]
    ring
  have hFr (y : ℝ) (hy : z ≤ y) : G y = fR y := by
    unfold G stringExpGreen fR
    rw [min_eq_right hy,max_eq_left hy]
    ring
  have hDL (y : ℝ) : HasDerivAt fL (L y) y := by
    have h := (stringExpSolution_ode m hm hc 1 (by norm_num)).1 y
    unfold L stringExpGreenLeftSlope
    rw [h.deriv]
    exact h.const_mul _
  have hDR (y : ℝ) : HasDerivAt fR (R y) y := by
    have h := (stringExpSolution_ode m hm hc (-1) (by norm_num)).1 y
    unfold R stringExpGreenRightSlope
    rw [h.deriv]
    exact h.const_mul _
  have hDI := stringExpGreenSlope_integrable m hm hc z
  have hDLc : Continuous L :=
    continuous_const.mul (locallyAC_continuous (stringExpSolution_ode m hm hc 1 (by norm_num)).2.2)
  have hDRc : Continuous R :=
    continuous_const.mul (locallyAC_continuous (stringExpSolution_ode m hm hc (-1) (by norm_num)).2.2)
  have hI₀ : (∫ x in Iic A, D x) = 0 := by
    have he : D =ᵐ[volume.restrict (Iic A)] (fun _ => 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      exact (hL x hx).2
    rw [integral_congr_ae he]
    simp
  have hIntA (y : ℝ) : (∫ x in A..y, D x) = ∫ x in Iic y, D x := by
    have h := intervalIntegral.integral_Iio_sub_Iio' (a := A) (b := y)
      hDI.integrableOn hDI.integrableOn
    rw [← integral_Iic_eq_integral_Iio,← integral_Iic_eq_integral_Iio,hI₀,sub_zero] at h
    exact h.symm
  have hfirst (y : ℝ) (hy : y ≤ z) : (∫ x in A..y, D x) = G y-G A := by
    have he : (∫ x in A..y, D x) = ∫ x in A..y, L x := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hz : x ≤ z := hx.2.trans (max_le hA.le hy)
      exact ite_eq_left hz
    rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDL x)
      (hDLc.intervalIntegrable A y),hFl y hy,hFl A hA.le]
  refine ⟨G A,fun y => ?_⟩
  change G y = G A+∫ x in Iic y, D x
  rw [← hIntA]
  rcases le_total y z with hy | hy
  · rw [hfirst y hy]
    ring
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hDI.intervalIntegrable (a := A) (b := z)) (hDI.intervalIntegrable (a := z) (b := y)),
      hfirst z le_rfl]
    have hlast : (∫ x in z..y, D x) = G y-G z := by
      have h : (∫ x in z..y, D x) = ∫ x in z..y, R x := by
        rw [intervalIntegral.integral_of_le hy,intervalIntegral.integral_of_le hy]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro x hx
        exact ite_eq_right hx.1.not_ge
      rw [h,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDR x)
        (hDRc.intervalIntegrable z y),hFr y hy,hFr z le_rfl]
    rw [hlast]
    ring

end
end PersymmetricExtremals.Chains.StringMeasure
