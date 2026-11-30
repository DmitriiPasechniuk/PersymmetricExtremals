import PersymmetricExtremals.Chains.SineContinuum.CuspComplexTheta
import PersymmetricExtremals.Chains.SineContinuum.ThetaEndpointDecay
import Mathlib.Analysis.MellinTransform

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter Set MeasureTheory Asymptotics
open scoped Real Topology

noncomputable section

/-- The theta product multiplied by four in (8.5). -/
def cuspThetaEnergyCore (r : ℝ) : ℝ :=
  4*thetaTwo r^6*thetaFour r^6

/-- The theta product without the factor (r) for the moments in (8.1). -/
def cuspThetaMomentCore (a : ℕ) (r : ℝ) : ℝ :=
  thetaTwo r^(4+4*a)*thetaThree r^(4-4*a)*thetaFour r^4

private theorem thetaCoreMellin_data {Z F : ℝ → ℝ} {m : ℕ} {a L : ℝ} (ha : 0 < a)
    (hZ : ∀ r > 0, Z r = r^m * F r)
    (hF : ContinuousOn (fun r : ℝ => (F r : ℂ)) (Ioi 0))
    (hL : Tendsto (fun r => Z r / (r^m * Real.exp (-a*r))) atTop (𝓝 L))
    (h₀ : ∀ s : ℝ, Tendsto (fun r => Z r/r^s) (𝓝[>] 0) (𝓝 0)) :
    (∀ s : ℂ, MellinConvergent (fun r => (F r : ℂ)) s) ∧
    Differentiable ℂ (mellin (fun r => (F r : ℂ))) := by
  have hloc := hF.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  have htop : (fun r => (F r : ℂ)) =O[atTop] (fun r => Real.exp (-a*r)) := by
    apply IsBigO.of_bound (|L|+1)
    have hm := ((continuous_abs.tendsto L).comp hL).eventually_lt_const (lt_add_one |L|)
    filter_upwards [eventually_gt_atTop (0:ℝ), hm] with r hr hm
    rw [Function.comp_apply, hZ r hr, mul_div_mul_left _ _ (pow_ne_zero m hr.ne'),
      abs_div, Real.abs_exp] at hm
    rw [norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    exact (div_lt_iff₀ (Real.exp_pos _)).mp hm |>.le
  have hbot (b : ℝ) : (fun r => (F r : ℂ)) =O[𝓝[>] 0] (fun r => r^(-b)) := by
    apply IsBigO.of_bound 1
    have hm := ((continuous_abs.tendsto 0).comp (h₀ ((m:ℝ)-b))).eventually_lt_const
      (by simp : |(0:ℝ)| < 1)
    filter_upwards [self_mem_nhdsWithin,hm] with r hr hm
    have hr' : 0 < r := hr
    rw [Function.comp_apply, hZ r hr', sub_eq_add_neg, Real.rpow_add hr',
      Real.rpow_natCast, mul_div_mul_left _ _ (pow_ne_zero m hr'.ne'),
      abs_div, abs_of_pos (Real.rpow_pos_of_pos hr' _)] at hm
    rw [norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hr' _), one_mul]
    simpa only [one_mul] using (div_lt_iff₀ (Real.rpow_pos_of_pos hr' _)).mp hm |>.le
  exact ⟨fun s => mellinConvergent_of_isBigO_rpow_exp ha hloc htop (hbot (s.re-1))
      (sub_lt_self _ zero_lt_one),
    fun s => mellin_differentiableAt_of_isBigO_rpow_exp ha hloc htop (hbot (s.re-1))
      (sub_lt_self _ zero_lt_one)⟩

private theorem cuspThetaContinuousOn :
    ContinuousOn (fun r : ℝ => (thetaTwo r : ℂ)) (Ioi 0) ∧
    ContinuousOn (fun r : ℝ => (thetaThree r : ℂ)) (Ioi 0) ∧
    ContinuousOn (fun r : ℝ => (thetaFour r : ℂ)) (Ioi 0) := by
  have hi : Continuous cuspImaginary := by unfold cuspImaginary; fun_prop
  have h (r : ℝ) (hr : 0 < r) := cuspComplexTheta_differentiableAt
    (z := cuspImaginary r) (by simpa using hr)
  refine ⟨?_,?_,?_⟩
  · have hc : ContinuousOn (fun r : ℝ => cuspComplexThetaTwo (cuspImaginary r)) (Ioi 0) :=
      fun r hr => ((h r hr).1.continuousAt.comp hi.continuousAt).continuousWithinAt
    exact hc.congr fun r _ => (cuspComplexTheta_imaginary r).1.symm
  · have hc : ContinuousOn (fun r : ℝ => cuspComplexThetaThree (cuspImaginary r)) (Ioi 0) :=
      fun r hr => ((h r hr).2.1.continuousAt.comp hi.continuousAt).continuousWithinAt
    exact hc.congr fun r _ => (cuspComplexTheta_imaginary r).2.1.symm
  · have hc : ContinuousOn (fun r : ℝ => cuspComplexThetaFour (cuspImaginary r)) (Ioi 0) :=
      fun r hr => ((h r hr).2.2.continuousAt.comp hi.continuousAt).continuousWithinAt
    exact hc.congr fun r _ => (cuspComplexTheta_imaginary r).2.2.symm

theorem cuspThetaEnergyCore_mellin_data :
    (∀ s : ℂ, MellinConvergent (fun r => (cuspThetaEnergyCore r : ℂ)) s) ∧
    Differentiable ℂ (mellin (fun r => (cuspThetaEnergyCore r : ℂ))) := by
  obtain ⟨h₂,_,h₄⟩ := cuspThetaContinuousOn
  have hc : ContinuousOn (fun r => (cuspThetaEnergyCore r : ℂ)) (Ioi 0) := by
    simp only [cuspThetaEnergyCore,ofReal_mul,ofReal_ofNat,ofReal_pow]
    exact (continuousOn_const.mul (h₂.pow 6)).mul (h₄.pow 6)
  refine thetaCoreMellin_data (Z:=fun r => 4*thetaEnergyAt r) (m:=2) (L:=256)
    (by positivity : 0 < (3/2)*π)
    (fun r _ => by unfold thetaEnergyAt cuspThetaEnergyCore; ring) hc ?_ ?_
  · simpa only [← mul_div_assoc, show (4:ℝ)*64=256 by norm_num] using
      thetaEnergy_normalized_limit.const_mul (4:ℝ)
  · intro s
    simpa only [← mul_div_assoc, mul_zero] using
      (thetaEnergy_small_flat s).const_mul (4:ℝ)

theorem cuspThetaMomentCore_mellin_data {a : ℕ} (ha : a ≤ 1) :
    (∀ s : ℂ, MellinConvergent (fun r => (cuspThetaMomentCore a r : ℂ)) s) ∧
    Differentiable ℂ (mellin (fun r => (cuspThetaMomentCore a r : ℂ))) := by
  obtain ⟨h₂,h₃,h₄⟩ := cuspThetaContinuousOn
  have hc : ContinuousOn (fun r => (cuspThetaMomentCore a r : ℂ)) (Ioi 0) := by
    simp only [cuspThetaMomentCore,ofReal_mul,ofReal_pow]
    exact ((h₂.pow _).mul (h₃.pow _)).mul (h₄.pow _)
  refine thetaCoreMellin_data (m:=1) (L:=(2:ℝ)^(4+4*a)) (by positivity : 0 < π*(1+(a : ℝ)))
    (fun r _ => by unfold thetaMomentAt cuspThetaMomentCore; ring)
    hc ?_ (thetaMoment_small_flat ha)
  simpa only [pow_one] using thetaMoment_normalized_limit a

end
end PersymmetricExtremals.Chains.SineContinuum
