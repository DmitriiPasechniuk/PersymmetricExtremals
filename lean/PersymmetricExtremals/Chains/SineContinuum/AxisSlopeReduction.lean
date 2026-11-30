import PersymmetricExtremals.Chains.SineContinuum.AxisKernelShiftedIntegrated
import PersymmetricExtremals.Chains.SineContinuum.AxisKernelVariation
import PersymmetricExtremals.Chains.SineContinuum.AxisKernelTailComplete
import PersymmetricExtremals.Chains.SineContinuum.PeriodRoundedValues
import PersymmetricExtremals.Chains.SineContinuum.ProfileXiFactorization

namespace PersymmetricExtremals.Chains.SineContinuum

open MeasureTheory Set

noncomputable section

private theorem axisXiOne_D_integral_le (n : ℕ) :
    (∫ u in Ioi (0:ℝ), axisXiOne u*axisLegendreD n u)≤axisIntegratedKernel n := by
  refine setIntegral_mono_on (axisXiOne_D_integrable n) (axisIntegratedKernel_integrable n)
    measurableSet_Ioi ?_
  intro u hu
  have hX : axisXiOne u≤axisXi u := by
    rw [axisXi_eq_shifted_add_negative]
    unfold axisRDerivNegative
    linarith [le_max_right (-(deriv axisR u)) 0]
  exact mul_le_mul_of_nonneg_right hX (axisLegendreD_pos n hu).le

/-- The monotonicity conclusion obtained after identifying the difference
`ξ̃_(n+1) − ξ̃_n` with the integrable difference kernel. -/
theorem axisSlope_of_difference
    (hDifference : ∀ n : ℕ, profileXiTilde (n+1)-profileXiTilde n =
      -2*(∫ u in Ioi (0:ℝ), axisXiOne u*axisLegendreD n u)) :
    (∀ n : ℕ, -2*axisIntegratedKernel n≤profileXiTilde (n+1)-profileXiTilde n) ∧
    axisIntegratedKernel 3=-(1/2)*(profileXiTilde 4-profileXiTilde 3)+2*axisKernelTail ∧
    axisIntegratedKernel 3 < -(1/100)+(1/250) ∧
    (∀ n≥3, axisIntegratedKernel n<0) ∧ StrictMonoOn profileXiTilde (Ici 3) ∧
    (∀ n≥3, profileOmega (n+1)<profileOmega n) := by
  have hL (n : ℕ) : -2*axisIntegratedKernel n≤profileXiTilde (n+1)-profileXiTilde n := by
    rw [hDifference]
    exact mul_le_mul_of_nonpos_left (axisXiOne_D_integral_le n) (by norm_num)
  have hThree : axisIntegratedKernel 3=-(1/2)*(profileXiTilde 4-profileXiTilde 3)+2*axisKernelTail := by
    have h := hDifference 3
    rw [axisIntegratedKernel_three_correction]
    linarith only [h]
  have hThreeNeg : axisIntegratedKernel 3 < -(1/100)+(1/250) := by
    rw [hThree]
    linarith only [profileXiTilde_four_sub_three,axisKernelTail_lt]
  obtain ⟨u,_,_,_,_,hU⟩ := axisIntegratedKernel_variation
  have hN (n : ℕ) (hn : 3≤n) : axisIntegratedKernel n<0 := by
    induction n, hn using Nat.le_induction with
    | base => exact hThreeNeg.trans (by norm_num)
    | succ n hn ih =>
      obtain ⟨hx,_,_,_,hStep⟩ := hU n
      exact hStep.trans_lt (mul_neg_of_pos_of_neg hx ih)
  have hInc : StrictMonoOn profileXiTilde (Ici 3) := by
    apply strictMonoOn_of_lt_succ ordConnected_Ici
    intro n _ hn _
    change profileXiTilde n<profileXiTilde (n+1)
    have h := hL n
    linarith only [h,hN n hn]
  exact ⟨hL,hThree,hThreeNeg,hN,hInc,fun n hn => profileOmega_succ_lt_of_xiTilde_increasing hInc hn⟩

end
end PersymmetricExtremals.Chains.SineContinuum
