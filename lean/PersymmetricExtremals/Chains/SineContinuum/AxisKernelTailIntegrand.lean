import PersymmetricExtremals.Chains.SineContinuum.AxisLegendreTail
import PersymmetricExtremals.Chains.SineContinuum.AxisKernelComplement
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The negative part of the derivative of the concrete kernel input. -/
def axisRDerivNegative (u : ℝ) : ℝ := max (-deriv axisR u) 0

/-- The integrand of (6.8) on the positive real axis. -/
def axisKernelTailIntegrand (u : ℝ) : ℝ := axisRDerivNegative u * axisLegendreD 3 u

/-- The tail integral of Proposition 6.4. -/
def axisKernelTail : ℝ := ∫ u in Ioi (0:ℝ), axisKernelTailIntegrand u

/-- The integration coordinate in the tail calculation of Appendix B.5. -/
def axisTailT (u : ℝ) : ℝ := π * axisPeriod u

theorem axisTail_nome_eq (u : ℝ) : exp (-axisTailT u) = axisComplementNome u := by
  unfold axisTailT axisComplementNome
  rw [neg_mul]

theorem axisTailT_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt axisTailT (2 / axisATwo u) u := by
  have h := (axisPeriod_hasDerivAt hu).const_mul π
  change HasDerivAt axisTailT _ u at h
  convert h using 1
  field_simp [pi_ne_zero, (axisA_pos hu).2.ne']

theorem axisTailT_strictMonoOn : StrictMonoOn axisTailT (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hu => (axisTailT_hasDerivAt hu).continuousAt.continuousWithinAt) ?_
  intro u hu
  rw [interior_Ioi] at hu
  rw [(axisTailT_hasDerivAt hu).deriv]
  exact div_pos (by norm_num) (axisA_pos hu).2

/-- The first equality in the tail computation, obtained by differentiating the
complementary-nome expression for the R. -/
theorem axisR_neg_derivative_formula {u : ℝ} (hu : 0 < u) :
    let a := axisATwo u
    let ap := deriv axisATwo u
    let s := axisPeriod u;
    -deriv axisR u = a/2 * (ap*s^2*(s^2-1) + 2*s*(2*s^2-1)/π) := by
  have ha : HasDerivAt axisATwo (deriv axisATwo u) u :=
    ((axisSquare_differentiable₃ axisPsiTwo_secondOrder) u hu).1.hasDerivAt
  have hs := axisPeriod_hasDerivAt hu
  have he : axisR =ᶠ[𝓝 u] fun t => axisATwo t^2*axisPeriod t^2*(1-axisPeriod t^2)/4 :=
    (show ∀ᶠ t in 𝓝 u, 0 < t from Ioi_mem_nhds hu).mono fun t ht => by
      linear_combination (axisR_nome_forms ht).2.2 / 4
  have hd := ((((ha.pow 2).mul (hs.pow 2)).mul ((hs.pow 2).const_sub 1)).div_const 4)
    |>.congr_of_eventuallyEq he
  have h := hd.deriv
  norm_num [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply] at h
  rw [h]
  have hp := (axisA_pos hu).2.ne'
  field_simp [pi_ne_zero, hp]
  ring

theorem axisR_negative_nome_bound {u : ℝ} (hu : 0 < u)
    (hap : 0 ≤ nomePiOne (axisComplementNome u)) :
    axisRDerivNegative u ≤ axisATwo u/2 *
      ((nomePiOne (axisComplementNome u)/nomePi (axisComplementNome u))*axisPeriod u^4 +
        4*axisPeriod u^3/π) := by
  let s := axisPeriod u
  let a := axisATwo u
  let p := nomePiOne (axisComplementNome u) / nomePi (axisComplementNome u)
  have hp : 0 ≤ p := div_nonneg hap (nomePi_pos hu).le
  have hs : 0 < s := axisPeriod_pos hu
  have ha : 0 < a := (axisA_pos hu).2
  have h₀ : 0 ≤ a/2*(p*s^4+4*s^3/π) := by positivity
  have hd : -deriv axisR u = a / 2 * (p*s^2*(s^2-1)+2*s*(2*s^2-1)/π) := by
    rw [axisR_neg_derivative_formula hu, (axisATwo_nome_derivative hu).1]
  unfold axisRDerivNegative
  rw [hd]
  apply max_le _ h₀
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : p*s^2*(s^2-1)+2*s*(2*s^2-1)/π = p*s^4+4*s^3/π-(p*s^2+2*s/π) := by ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem axisTail_sinh_nome {u : ℝ} (hu : 0 < u) :
    sinh u = axisATwo u/(16*axisComplementNome u*sigma₁ (axisComplementNome u)^4) := by
  let r := axisComplementNome u
  let s := axisPeriod u
  have hs : 0 < s := axisPeriod_pos hu
  have hr : 0 < r := exp_pos _
  have hr₁ : r < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos pi_pos) hs)
  have hσ : 0 < sigma₁ r := zero_lt_one.trans_le (sigma₁_lower hr.le hr₁)
  have he : exp (-π*s/4)^4 = r := by
    rw [← exp_nat_mul]
    change exp ((4:ℝ)*(-π*s/4)) = exp (-π*s)
    congr 1
    ring
  have hθ : thetaTwoNome r^4 = 16*r*sigma₁ r^4 := by
    unfold thetaTwoNome
    have hArg : exp (-π*s) = r := rfl
    rw [show -log r/π = s from (axis_nome_arguments u).2, thetaTwo_sigma₁ hs, hArg, mul_pow, mul_pow, he]
    norm_num
  obtain ⟨_, _, _, _, _, _, h, _⟩ := axis_nome_modes hu
  rw [hθ] at h
  have hSh := sinh_pos_iff.mpr hu
  have hb : 0 < 16*r*sigma₁ r^4 := by positivity
  apply (eq_div_iff hb.ne').mpr
  linear_combination -(div_eq_iff hSh.ne').mp h

/-- The integrand in the intermediate majorizing integral of Appendix B.5. -/
def axisKernelTailEnvelope (t : ℝ) : ℝ :=
  let r := exp (-t)
  (16^7/(1225*32*π^4)) * (exp (-7*t) *
    (sigma₁ r^28 / nomePi r^10) * ((nomePiOne r / nomePi r)*t+4)*t^3)

theorem axisKernelTailIntegrand_nonneg {u : ℝ} (hu : 0 < u) :
    0 ≤ axisKernelTailIntegrand u :=
  mul_nonneg (le_max_right _ _) (axisLegendreD_three_bounds hu).1

theorem axisKernelTailIntegrand_measurable :
    AEStronglyMeasurable axisKernelTailIntegrand (volume.restrict (Ioi (0:ℝ))) := by
  have hm : Measurable axisRDerivNegative :=
    ((measurable_deriv axisR).neg).max measurable_const
  have hW (n : ℕ) : ContinuousOn (axisLegendreW n) (Ioi 0) := by
    have hC : ContinuousOn (axisLegendreMode n) (Ioi 0) :=
      fun t ht => ((axisLegendreMode_secondOrder n t ht).1.continuousAt).continuousWithinAt
    exact hC.pow 2
  have hD : ContinuousOn (axisLegendreD 3) (Ioi 0) := (hW _).sub (hW _)
  have hDm := hD.aemeasurable (μ := volume) measurableSet_Ioi
  exact (hm.aemeasurable.mul hDm).aestronglyMeasurable

theorem axisKernelTailIntegrand_zero {u : ℝ} (h : 0 ≤ deriv axisR u) :
    axisKernelTailIntegrand u = 0 := by
  unfold axisKernelTailIntegrand axisRDerivNegative
  rw [max_eq_right (neg_nonpos.mpr h), zero_mul]

theorem axisKernelTailIntegrand_le {u : ℝ} (hu : 0 < u)
    (hap : 0 ≤ nomePiOne (axisComplementNome u)) :
    axisKernelTailIntegrand u ≤ (2/axisATwo u) * axisKernelTailEnvelope (axisTailT u) := by
  let r := axisComplementNome u
  let s := axisPeriod u
  let a := axisATwo u
  let p := nomePiOne r / nomePi r
  have hs : 0 < s := axisPeriod_pos hu
  have ha : 0 < a := (axisA_pos hu).2
  have hPi : 0 < nomePi r := nomePi_pos hu
  have hr : 0 < r := exp_pos _
  have hr₁ : r < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos pi_pos) hs)
  have hσ : 0 < sigma₁ r := zero_lt_one.trans_le (sigma₁_lower hr.le hr₁)
  have hp : 0 ≤ p := div_nonneg hap hPi.le
  have ha₂ : a = 2*nomePi r^2 := (axis_nome_modes hu).2.2.2.2.2.1
  have hd := axisLegendreD_three_bounds hu
  have hD := hd.2.1.le.trans hd.2.2
  have hV := axisR_negative_nome_bound hu hap
  change _ ≤ (2/a) * _
  calc
    _ ≤ (a/2*(p*s^4+4*s^3/π))*(4/(1225*sinh u^7)) :=
      mul_le_mul hV hD hd.1 (by positivity)
    _ = _ := by
      have hr₇ : exp (-7*axisTailT u) = r^7 := by
        have hArg : exp (-axisTailT u) = r := axisTail_nome_eq u
        rw [← hArg, ← exp_nat_mul]
        congr 1
        push_cast
        ring
      have hArg : exp (-axisTailT u) = r := axisTail_nome_eq u
      simp only [axisKernelTailEnvelope, hArg, hr₇]
      rw [axisTail_sinh_nome hu]
      change (a / 2 * (p*s^4+4*s^3/π)) * (4/(1225*(a/(16*r*sigma₁ r^4))^7)) =
        2/a *
          (16^7/(1225*32*π^4)*(r^7*(sigma₁ r^28/nomePi r^10)*(p*(π*s)+4)*(π*s)^3))
      rw [ha₂]
      field_simp [pi_ne_zero, hPi.ne', hr.ne', hσ.ne']
      ring

end

end PersymmetricExtremals.Chains.SineContinuum
