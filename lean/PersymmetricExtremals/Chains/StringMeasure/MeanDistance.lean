import PersymmetricExtremals.Chains.StringMeasure.QuantileMeasure
import Mathlib.MeasureTheory.Measure.Prod

namespace PersymmetricExtremals.Chains.StringMeasure

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

private def crosses (x y z : ℝ) : ℝ≥0∞ :=
  (Ico x y).indicator (fun _ => 1) z

private theorem crosses_measurable_yz (x : ℝ) :
    Measurable (fun yz : ℝ × ℝ => crosses x yz.1 yz.2) := by
  apply Measurable.ite
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))
    measurable_const measurable_const

private theorem crosses_lintegral (x y : ℝ) :
    (∫⁻ z, crosses x y z) = ENNReal.ofReal (y - x) := by
  change (∫⁻ z, (Ico x y).indicator (fun _ => (1 : ℝ≥0∞)) z) = _
  rw [lintegral_indicator_const measurableSet_Ico, one_mul, Real.volume_Ico]

/-- The mean positive difference of two independent samples equals the
integral of the distribution function times its complement. -/
theorem cdf_meanPositiveDifference (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (y - x) ∂μ ∂μ) =
      ∫⁻ z, ENNReal.ofReal (cdf μ z * (1 - cdf μ z)) := by
  calc
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ z, crosses x y z ∂volume ∂μ ∂μ := by
      simp only [crosses_lintegral]
    _ = ∫⁻ x, ∫⁻ z, ∫⁻ y, crosses x y z ∂μ ∂volume ∂μ := by
      apply lintegral_congr
      intro x
      exact lintegral_lintegral_swap (crosses_measurable_yz x).aemeasurable
    _ = ∫⁻ z, ∫⁻ x, ∫⁻ y, crosses x y z ∂μ ∂μ ∂volume := by
      apply lintegral_lintegral_swap
      have hm : Measurable (fun q : (ℝ × ℝ) × ℝ => crosses q.1.1 q.2 q.1.2) :=
        Measurable.ite
          ((measurableSet_le measurable_fst.fst measurable_fst.snd).inter
            (measurableSet_lt measurable_fst.snd measurable_snd))
          measurable_const measurable_const
      exact hm.lintegral_prod_right'.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro z
      have h (x : ℝ) :
          (∫⁻ y, crosses x y z ∂μ) = (Iic z).indicator (fun _ => μ (Ioi z)) x := by
        by_cases hx : x ≤ z
        · have hp (y : ℝ) : crosses x y z = (Ioi z).indicator (fun _ => 1) y := by
            simp [crosses, Set.indicator_apply, hx, mem_Ico, mem_Ioi]
          simp_rw [hp]
          rw [lintegral_indicator_const measurableSet_Ioi, one_mul,
            Set.indicator_of_mem (show x ∈ Iic z from hx)]
        · have hp (y : ℝ) : crosses x y z = 0 := by
            simp [crosses, hx]
          simp_rw [hp]
          rw [lintegral_zero, Set.indicator_of_notMem (show x ∉ Iic z from hx)]
      simp_rw [h]
      rw [lintegral_indicator_const measurableSet_Iic, ← ofReal_cdf, ← compl_Iic,
        prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf]
      have hs : 1 - ENNReal.ofReal (cdf μ z) = ENNReal.ofReal (1 - cdf μ z) := by
        rw [ENNReal.ofReal_sub 1 (cdf_nonneg μ z), ENNReal.ofReal_one]
      rw [hs, mul_comm, ← ENNReal.ofReal_mul (cdf_nonneg μ z)]

theorem cdf_meanDistance (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal |x - y| ∂μ ∂μ) =
      2 * ∫⁻ z, ENNReal.ofReal (cdf μ z * (1 - cdf μ z)) := by
  have habs (x y : ℝ) : ENNReal.ofReal |x - y| =
      ENNReal.ofReal (x-y) + ENNReal.ofReal (y-x) := by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), ENNReal.ofReal_eq_zero.mpr (sub_nonpos.2 h),
        zero_add, neg_sub]
    · rw [abs_of_nonneg (sub_nonneg.2 h), ENNReal.ofReal_eq_zero.mpr (sub_nonpos.2 h), add_zero]
  have hm : Measurable (fun xy : ℝ × ℝ => ENNReal.ofReal (xy.1 - xy.2)) := by fun_prop
  have hsplit (x : ℝ) :
      (∫⁻ y, ENNReal.ofReal |x-y| ∂μ) =
        (∫⁻ y, ENNReal.ofReal (x-y) ∂μ) + (∫⁻ y, ENNReal.ofReal (y-x) ∂μ) := by
    simp_rw [habs]
    exact lintegral_add_left (by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal (x-y))) _
  simp_rw [hsplit]
  rw [lintegral_add_left hm.lintegral_prod_right', lintegral_lintegral_swap hm.aemeasurable,
    cdf_meanPositiveDifference, two_mul]

end
end PersymmetricExtremals.Chains.StringMeasure
