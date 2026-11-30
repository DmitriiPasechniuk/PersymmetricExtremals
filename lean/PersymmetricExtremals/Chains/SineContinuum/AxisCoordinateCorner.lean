import PersymmetricExtremals.Chains.SineContinuum.AxisModeWronskian
import Mathlib.Analysis.Calculus.MeanValue

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set

noncomputable section

private def axisHalfTanh (u : ℝ) : ℝ := tanh (u/2)

private theorem axisHalfTanh_derivative (u : ℝ) :
    HasDerivAt axisHalfTanh ((1-axisHalfTanh u^2)/2) u := by
  have h := (((hasDerivAt_sinh (u/2)).div (hasDerivAt_cosh (u/2)) (cosh_pos (u/2)).ne').comp u
    ((hasDerivAt_id u).div_const 2))
  convert h using 1
  · funext v
    simp [axisHalfTanh,tanh_eq_sinh_div_cosh]
  · unfold axisHalfTanh
    rw [tanh_eq_sinh_div_cosh]
    field_simp [(cosh_pos (u/2)).ne']

private theorem axisHalfTanh_zero : axisHalfTanh 0=0 := by
  simp [axisHalfTanh,tanh_eq_sinh_div_cosh]

private theorem axisHalfTanh_nonneg {u : ℝ} (hu : 0≤u) :
    0≤axisHalfTanh u := by
  unfold axisHalfTanh
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.mpr (by linarith)) (cosh_pos _).le

private theorem axisHalfTanh_le {u : ℝ} (hu : 0≤u) : axisHalfTanh u≤u/2 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := axisHalfTanh) (a := (0:ℝ)) (b := u) (C := (1/2:ℝ))
    (fun x _ => (axisHalfTanh_derivative x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_of_nonneg]
      · nlinarith only [sq_nonneg (axisHalfTanh x)]
      · exact div_nonneg (sub_nonneg.mpr (tanh_sq_lt_one (x/2)).le) (by norm_num))
    u ⟨hu,le_rfl⟩
  rw [axisHalfTanh_zero,sub_zero,Real.norm_of_nonneg (axisHalfTanh_nonneg hu),sub_zero] at h
  linarith only [h]

private theorem axisHalfTanh_corner {u : ℝ} (hu : 0≤u) :
    |axisHalfTanh u-u/2|≤u^3/8 := by
  let f (x : ℝ) := axisHalfTanh x-x/2
  have hF (x : ℝ) : HasDerivAt f (-(axisHalfTanh x)^2/2) x := by
    have h := (axisHalfTanh_derivative x).sub ((hasDerivAt_id x).div_const 2)
    change HasDerivAt f ((1-axisHalfTanh x^2)/2-1/2) x at h
    apply h.congr_deriv
    ring
  have hB (x : ℝ) (hx : x ∈ Ico (0:ℝ) u) : ‖-(axisHalfTanh x)^2/2‖≤u^2/8 := by
    have hL : (axisHalfTanh x)^2≤(u/2)^2 :=
      pow_le_pow_left₀ (axisHalfTanh_nonneg hx.1) ((axisHalfTanh_le hx.1).trans (by linarith [hx.2])) _
    rw [Real.norm_eq_abs,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))]
    nlinarith only [hL]
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := f) (a := (0:ℝ)) (b := u) (C := u^2/8)
    (fun x _ => (hF x).hasDerivWithinAt) hB u ⟨hu,le_rfl⟩
  have h0 : f 0=0 := by simp [f,axisHalfTanh_zero]
  simpa only [h0,sub_zero,Real.norm_eq_abs,show u^2/8*u=u^3/8 by ring] using h

/-- Quantitative form of `λ = u²/4 + O(u⁴)` on the imaginary axis. -/
theorem axisLambda_corner {u : ℝ} (hu : 0≤u) :
    |axisLambda u-u^2/4|≤u^4/8 ∧ axisLambda u≤u^2/4 := by
  have h₀ := axisHalfTanh_nonneg hu
  have h₁ := axisHalfTanh_le hu
  have h₂ := axisHalfTanh_corner hu
  change |axisHalfTanh u^2-u^2/4|≤u^4/8 ∧ axisHalfTanh u^2≤u^2/4
  have hPlus : 0≤axisHalfTanh u+u/2 := by positivity
  refine ⟨?_,?_⟩
  · rw [show axisHalfTanh u^2-u^2/4=(axisHalfTanh u-u/2)*(axisHalfTanh u+u/2) by ring,
      abs_mul,abs_of_nonneg hPlus]
    calc
      _ ≤ (u^3/8)*u := mul_le_mul h₂ (by linarith only [h₁]) hPlus (by positivity)
      _ = _ := by ring
  · simpa only [div_pow,show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ h₀ h₁ 2

theorem axisLambda_corner_lower {u : ℝ} (hu : 0≤u) (hu₁ : u≤1) :
    u^2/8≤axisLambda u := by
  have h₁ := neg_le_of_abs_le (axisLambda_corner hu).1
  have hsq : u^2≤1 := by simpa using pow_le_pow_left₀ hu hu₁ 2
  have h₂ : u^4≤u^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg u)]
  linarith only [h₁,h₂]

/-- The common axis amplitude divided by `√u` is within order `u²` of one. -/
theorem axisAmplitude_corner {u : ℝ} (hu : 0<u) :
    let a := axisAmplitude u/sqrt u
    0≤a ∧ a≤1 ∧ |a-1|≤u^2/4 := by
  intro a
  have hp := axisLambda_mem hu
  have hs := sqrt_pos.mpr hu
  have hP : 0≤axisLambda u := hp.1.le
  have h₀ : 0≤a := by unfold a axisAmplitude; positivity
  have hPower : (axisLambda u ^ (1/4:ℝ))^2=sqrt (axisLambda u) := by
    rw [← rpow_mul_natCast hp.1.le,sqrt_eq_rpow,show (1/4:ℝ)*((2:ℕ):ℝ)=1/2 by norm_num]
  have hE : a^2=2*axisHalfTanh u/u := by
    unfold a axisAmplitude
    rw [div_pow,mul_pow,sq_sqrt (by norm_num),sq_sqrt hu.le,hPower,(axisLambda_hyperbolic hu).1]
    rfl
  have hA : a≤1 := by
    have h := axisHalfTanh_le hu.le
    rw [← sq_le_sq₀ h₀ zero_le_one,hE]
    exact (div_le_iff₀ hu).2 (by linarith only [h])
  refine ⟨h₀,hA,?_⟩
  have hRel : |a^2-1|=2*|axisHalfTanh u-u/2|/u := by
    rw [hE,show (2*axisHalfTanh u/u-1)=2*(axisHalfTanh u-u/2)/u by field_simp [hu.ne'],
      abs_div,abs_of_pos hu,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hTiny : |a^2-1|≤u^2/4 := by
    rw [hRel]
    apply (div_le_iff₀ hu).2
    linarith only [mul_le_mul_of_nonneg_left (axisHalfTanh_corner hu.le) (by norm_num : (0:ℝ)≤2)]
  rw [abs_of_nonpos (sub_nonpos.mpr hA)]
  have ha2 : a^2≤a := by nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr hA)]
  exact (by linarith only [ha2] : -(a-1)≤-(a^2-1)).trans ((neg_le_abs _).trans hTiny)

end
end PersymmetricExtremals.Chains.SineContinuum
