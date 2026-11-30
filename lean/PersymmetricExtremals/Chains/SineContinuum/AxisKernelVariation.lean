import PersymmetricExtremals.Chains.SineContinuum.AxisKernelIntegrated
import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineRatio
import PersymmetricExtremals.Chains.SineContinuum.NomeComplementSign

/-! The single sign change and the consecutive Legendre ratios give the variation step. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set

theorem axisIntegratedKernel_variation :
    ∃ u₁ ∈ Ioo (0:ℝ) axisUB, axisXi u₁ = 0 ∧
      (∀ u ∈ Ioo 0 u₁, axisXi u < 0) ∧ (∀ u > u₁, 0 < axisXi u) ∧
      ∀ n : ℕ, let x := axisLegendreD (n+1) u₁/axisLegendreD n u₁
        0 < x ∧
        (∀ u ∈ Ioo 0 u₁, 0 < axisLegendreD (n+1) u/axisLegendreD n u-x) ∧
        (∀ u > u₁, axisLegendreD (n+1) u/axisLegendreD n u-x < 0) ∧
        (∀ u > 0, axisXi u*(axisLegendreD (n+1) u-x*axisLegendreD n u) ≤ 0) ∧
        axisIntegratedKernel (n+1) ≤ x*axisIntegratedKernel n := by
  obtain ⟨u₁,hu₁,hzero,hneg,hpos⟩ := axisXi_small_sign
  have hpositive (u : ℝ) (hu : u₁ < u) : 0 < axisXi u := by
    by_cases hB : u ≤ axisUB
    · exact hpos u ⟨hu,hB⟩
    · have huv := hu₁.1.trans hu
      obtain ⟨hr,hy,_,hs⟩ := axis_complement_cutoff huv (le_of_not_ge hB)
      exact (axisXiZero_pos_of_nome_range huv hr hy hs).trans_le (le_max_right _ _)
  refine ⟨u₁,hu₁,hzero,hneg,hpositive,?_⟩
  intro n
  let x := axisLegendreD (n+1) u₁/axisLegendreD n u₁
  have hx : 0 < x := div_pos (axisLegendreD_pos (n+1) hu₁.1) (axisLegendreD_pos n hu₁.1)
  have hBefore (u : ℝ) (hu : u ∈ Ioo 0 u₁) : 0 < axisLegendreD (n+1) u/axisLegendreD n u-x := by
    apply sub_pos.mpr
    exact axisLegendreD_ratio_strictAnti n hu.1 hu₁.1 hu.2
  have hAfter (u : ℝ) (hu : u₁ < u) : axisLegendreD (n+1) u/axisLegendreD n u-x < 0 := by
    apply sub_neg.mpr
    exact axisLegendreD_ratio_strictAnti n hu₁.1 (hu₁.1.trans hu) hu
  have hProd (u : ℝ) (hu : 0 < u) : axisXi u*(axisLegendreD (n+1) u-x*axisLegendreD n u) ≤ 0 := by
    rcases lt_trichotomy u u₁ with hlt | heq | hgt
    · have hD := (lt_div_iff₀ (axisLegendreD_pos n hu)).1 (sub_pos.mp (hBefore u ⟨hu,hlt⟩))
      exact mul_nonpos_of_nonpos_of_nonneg (hneg u ⟨hu,hlt⟩).le (sub_nonneg.mpr hD.le)
    · rw [heq,hzero,zero_mul]
    · have hD := (div_lt_iff₀ (axisLegendreD_pos n hu)).1 (sub_neg.mp (hAfter u hgt))
      exact mul_nonpos_of_nonneg_of_nonpos (hpositive u hgt).le (sub_nonpos.mpr hD.le)
  have hInt := setIntegral_mono_on (axisIntegratedKernel_integrable (n+1))
    ((axisIntegratedKernel_integrable n).const_mul x) measurableSet_Ioi
    (fun u (hu : 0 < u) => by nlinarith only [hProd u hu])
  rw [integral_const_mul] at hInt
  exact ⟨hx,hBefore,hAfter,hProd,hInt⟩

end

end PersymmetricExtremals.Chains.SineContinuum
