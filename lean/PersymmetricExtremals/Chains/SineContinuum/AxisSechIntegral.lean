import PersymmetricExtremals.Chains.SineContinuum.AxisLegendreTail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The hyperbolic inequality used in the printed comparison for (Q_3). -/
theorem axisTail_hyperbolic_comparison (u z : ℝ) :
    2*sinh u*cosh (z/2)^2 ≤ cosh u+sinh u*cosh z := by
  have he : cosh z = 2*cosh (z/2)^2-1 := by
    calc
      cosh z = cosh (2*(z/2)) := by congr 1; ring
      _ = cosh (z/2)^2 + sinh (z/2)^2 := cosh_two_mul (z/2)
      _ = _ := by linarith [cosh_sq_sub_sinh_sq (z/2)]
  rw [he]
  have hc : sinh u ≤ cosh u := by
    rw [sinh_eq, cosh_eq]
    linarith [exp_pos (-u)]
  nlinarith only [hc]

private theorem half_tanh_derivative (u : ℝ) :
    HasDerivAt (fun v => tanh (v/2)) (1/(2*cosh (u/2)^2)) u := by
  have h := (((hasDerivAt_sinh (u/2)).div (hasDerivAt_cosh (u/2)) (cosh_pos (u/2)).ne').comp u
    ((hasDerivAt_id u).div_const 2))
  convert h using 1
  · funext v
    simp [tanh_eq_sinh_div_cosh]
  · field_simp [(cosh_pos (u/2)).ne']
    nlinarith only [cosh_sq_sub_sinh_sq (u/2)]

private theorem half_tanh_limit : Tendsto (fun v : ℝ => tanh (v/2)) atTop (𝓝 1) := by
  have he (x : ℝ) : tanh (x/2) = (1-exp (-x))/(1+exp (-x)) := by
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
    have h : exp (-(x/2)) = exp (x/2)*exp (-x) := by rw [← exp_add]; congr 1; ring
    rw [h]
    have hp : 1 + exp (-x) ≠ 0 := by positivity
    field_simp [(exp_pos (x/2)).ne', hp]
  have hneg : Tendsto Neg.neg atTop (atBot : Filter ℝ) := tendsto_neg_atTop_atBot
  have h := Real.tendsto_exp_atBot.comp hneg
  have hone : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have H := (hone.sub h).div (hone.add h)
    (by norm_num : (1+0:ℝ) ≠ 0)
  change Tendsto (fun x : ℝ => (1-exp (-x))/(1+exp (-x))) atTop (𝓝 ((1-0)/(1+0))) at H
  simp_rw [he]
  simpa only [sub_zero, add_zero, div_one] using H

/-- The explicit hyperbolic integral in the comparison for the third mode. -/
theorem axisTail_sech_integral :
    IntegrableOn (fun z : ℝ => 1 / cosh (z/2)^8) (Ioi 0) ∧
    (∫ z in Ioi (0:ℝ), 1 / cosh (z/2)^8) = 32/35 := by
  let f (x : ℝ) := tanh (x/2)
  let p (t : ℝ) := 2*(t-t^3+3/5*t^5-t^7/7)
  have hp (t : ℝ) : HasDerivAt p (2*(1-t^2)^3) t := by
    have h := (((((hasDerivAt_id t).sub ((hasDerivAt_id t).pow 3)).add
      (((hasDerivAt_id t).pow 5).const_mul (3/5:ℝ))).sub
      (((hasDerivAt_id t).pow 7).div_const 7)).const_mul 2)
    change HasDerivAt p _ t at h
    apply h.congr_deriv
    dsimp
    ring
  have hD (z : ℝ) : HasDerivAt (p ∘ f) (1/cosh (z/2)^8) z := by
    have h := (hp (f z)).comp z (half_tanh_derivative z)
    apply h.congr_deriv
    have hs : 1-f z^2 = 1/cosh (z/2)^2 := by
      unfold f
      rw [tanh_eq_sinh_div_cosh]
      field_simp [(cosh_pos (z/2)).ne']
      linarith [cosh_sq_sub_sinh_sq (z/2)]
    rw [hs]
    field_simp [(cosh_pos (z/2)).ne']
  have hL : Tendsto (p ∘ f) atTop (𝓝 (32/35:ℝ)) := by
    have hc : Continuous p := by unfold p; fun_prop
    have h : Tendsto p (𝓝 1) (𝓝 (p 1)) := hc.continuousAt
    have he : p 1 = 32/35 := by norm_num [p]
    rw [← he]
    exact h.comp half_tanh_limit
  have hN : ∀ z ∈ Ioi (0:ℝ), 0 ≤ 1/cosh (z/2)^8 := by intro z _; positivity
  have h0 : (p ∘ f) 0 = 0 := by simp [p, f]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun z _ => hD z) hN hL, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun z _ => hD z) hN hL, h0, sub_zero]

theorem axisTail_legendre_integral_comparison {u : ℝ} (hu : 0 < u) :
    realLegendreQ 3 (cosh u) ≤
      (16*sinh u^4)⁻¹ * (∫ z in Ioi (0:ℝ), 1/cosh (z/2)^8) ∧
    (16*sinh u^4)⁻¹ * (∫ z in Ioi (0:ℝ), 1/cosh (z/2)^8) = 2/(35*sinh u^4) := by
  have hs := sinh_pos_iff.mpr hu
  have hc := one_lt_cosh.mpr hu.ne'
  have he : cosh u^2 - 1 = sinh u^2 := by linarith [cosh_sq_sub_sinh_sq u]
  have h := realLegendreQ_three_bound hc
  rw [he, ← pow_mul] at h
  have hI : (16*sinh u^4)⁻¹ * (∫ z in Ioi (0:ℝ), 1/cosh (z/2)^8) = 2/(35*sinh u^4) := by
    rw [axisTail_sech_integral.2]
    field_simp [hs.ne']
    norm_num
  exact ⟨h.trans_eq hI.symm, hI⟩

end

end PersymmetricExtremals.Chains.SineContinuum
