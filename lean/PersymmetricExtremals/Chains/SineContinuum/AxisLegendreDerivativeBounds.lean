import PersymmetricExtremals.Chains.SineContinuum.AxisKernelWeightBounds

/-! Real derivative estimates for the Legendre modes. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Filter MeasureTheory Real Set
open scoped Interval Topology

theorem realLegendreQ_derivative_resolvent_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x > 1, |deriv (realLegendreQ n) x| ≤ C/(x^2-1) := by
  have hC : Continuous (legendre n) :=
    continuous_iff_continuousAt.mpr (fun t => (legendre_derivative n t).continuousAt)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hC.continuousOn : ContinuousOn (legendre n) (Icc (-1:ℝ) 1))
  let C := max B 1
  have hC₀ : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C,hC₀,?_⟩
  intro x hx
  let f (t : ℝ) := legendre n t/(x-t)^2
  let g (t : ℝ) := (1:ℝ)/(x-t)^2
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  have hP (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : 0 < x-t := sub_pos.mpr (ht.2.trans_lt hx)
  have hG : IntervalIntegrable g volume (-1:ℝ) 1 := by
    apply (continuousOn_const.div (by fun_prop) ?_).intervalIntegrable_of_Icc hab
    exact fun t ht => pow_ne_zero 2 (hP t ht).ne'
  have hI : IntervalIntegrable f volume (-1:ℝ) 1 :=
    (hC.continuousOn.div (by fun_prop) (fun t ht => pow_ne_zero 2 (hP t ht).ne')).intervalIntegrable_of_Icc hab
  have hGder (t : ℝ) (ht : t ∈ [[(-1:ℝ),1]]) : HasDerivAt (fun y => (x-y)⁻¹) (g t) t := by
    have ht' : t ∈ Icc (-1:ℝ) 1 := uIcc_of_le hab ▸ ht
    have h : HasDerivAt (fun y => (x-y)⁻¹) _ t :=
      ((hasDerivAt_const t x).sub (hasDerivAt_id t)).inv (hP t ht').ne'
    convert h using 1
    norm_num [g]
  have hGEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hGder hG
  have hInt : (∫ t in (-1:ℝ)..1, g t) = 2/(x^2-1) := by
    rw [hGEq]
    have hx₁ : x-1 ≠ 0 := (sub_pos.mpr hx).ne'
    have hx₂ : x+1 ≠ 0 := by linarith
    have hEq : x^2-1 = (x-1)*(x+1) := by ring
    rw [hEq]
    field_simp [hx₁,hx₂,show x-(-1)=x+1 by ring]
    ring
  have hPoint (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : ‖f t‖ ≤ C*g t := by
    change ‖legendre n t/(x-t)^2‖ ≤ C*(1/(x-t)^2)
    rw [norm_div,Real.norm_of_nonneg (sq_nonneg (x-t)),mul_one_div]
    exact div_le_div_of_nonneg_right ((hB t ht).trans (le_max_left _ _)) (sq_nonneg _)
  have hD : deriv (realLegendreQ n) x = -(1/2:ℝ)*(∫ t in (-1:ℝ)..1, f t) :=
    (realLegendreQ_hasDerivAt n hx).deriv
  have hFbound : ‖∫ t in (-1:ℝ)..1, f t‖ ≤ C*(2/(x^2-1)) := by
    calc
      _ ≤ ∫ t in (-1:ℝ)..1, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in (-1:ℝ)..1, C*g t := intervalIntegral.integral_mono_on hab hI.norm (hG.const_mul C) hPoint
      _ = _ := by rw [intervalIntegral.integral_const_mul,hInt]
  rw [← Real.norm_eq_abs,hD,norm_mul,norm_neg,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  calc
    _ ≤ (1/2:ℝ)*(C*(2/(x^2-1))) := mul_le_mul_of_nonneg_left hFbound (by norm_num)
    _ = _ := by ring

theorem axisLegendreMode_deriv_formula (n : ℕ) {u : ℝ} (hu : 0 < u) :
    deriv (axisLegendreMode n) u =
      (cosh u/(2*sinh u))*axisLegendreMode n u+
      (sqrt (sinh u)*sinh u)*deriv (realLegendreQ n) (cosh u) := by
  have hs := sinh_pos_iff.mpr hu
  have h₁ := (hasDerivAt_sqrt hs.ne').comp u (hasDerivAt_sinh u)
  have h₂ := ((realLegendreQ_hasDerivAt n (one_lt_cosh.mpr hu.ne')).differentiableAt.hasDerivAt).comp u
    (hasDerivAt_cosh u)
  have h : HasDerivAt (axisLegendreMode n) _ u := h₁.mul h₂
  rw [h.deriv]
  change (1/(2*sqrt (sinh u))*cosh u)*realLegendreQ n (cosh u)+
      sqrt (sinh u)*(deriv (realLegendreQ n) (cosh u)*sinh u) = _
  have hM : axisLegendreMode n u = sqrt (sinh u)*realLegendreQ n (cosh u) := rfl
  let v := sqrt (sinh u)
  have hv : 0 < v := sqrt_pos.mpr hs
  have hVS : v^2 = sinh u := sq_sqrt hs.le
  have hc : 1/(2*v)*cosh u = cosh u/(2*sinh u)*v := by
    rw [← hVS]
    field_simp [hv.ne']
  rw [hM]
  change (1/(2*v)*cosh u)*realLegendreQ n (cosh u)+
    v*(deriv (realLegendreQ n) (cosh u)*sinh u) = _
  rw [hc]
  ring

theorem axisLegendreW_deriv_formula (n : ℕ) {u : ℝ} (hu : 0 < u) :
    deriv (axisLegendreW n) u = 2*axisLegendreMode n u*deriv (axisLegendreMode n) u := by
  have h := ((axisLegendreMode_secondOrder n u hu).1.hasDerivAt.pow 2).deriv
  change deriv (axisLegendreW n) u = _ at h
  rw [h]
  ring

theorem axisLegendreW_second_deriv_formula (n : ℕ) {u : ℝ} (hu : 0 < u) :
    deriv (deriv (axisLegendreW n)) u = 2*(deriv (axisLegendreMode n) u)^2+
      2*(((n:ℝ)+1/2)^2-1/(4*sinh u^2))*axisLegendreW n u := by
  let f := axisLegendreMode n
  have h := axisLegendreMode_secondOrder n u hu
  have hD : HasDerivAt (fun t => 2*f t*deriv f t) _ u := (h.1.hasDerivAt.const_mul 2).mul h.2
  have he : deriv (axisLegendreW n) =ᶠ[𝓝 u] (fun t => 2*f t*deriv f t) :=
    (show ∀ᶠ t in 𝓝 u, 0 < t from Ioi_mem_nhds hu).mono (fun _ ht => axisLegendreW_deriv_formula n ht)
  rw [(hD.congr_of_eventuallyEq he).deriv]
  unfold axisLegendreW axisPotential
  change 2*deriv f u*deriv f u+(2*f u)*((((n:ℝ)+1/2)^2+-1/(4*sinh u^2))*f u) = _
  ring

end

end PersymmetricExtremals.Chains.SineContinuum
