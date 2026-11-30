import PersymmetricExtremals.Chains.SineContinuum.LegendreFormParameter
import PersymmetricExtremals.Chains.SineContinuum.ThetaPeriods
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set Filter
open scoped Topology
noncomputable section

/-- The elliptic parameter in the angular variable of Appendix A. -/
def angularParameter (s : ℝ) : ℝ := sin (s/2)^2

def leftMode (s : ℝ) : ℝ := hypergeometricF (angularParameter s)
def rightMode (s : ℝ) : ℝ := leftMode (π-s)

def leftFirst (s : ℝ) : ℝ := sin s / 2 * parameterFirst (angularParameter s)

def leftSecond (s : ℝ) : ℝ :=
  cos s / 2 * parameterFirst (angularParameter s) +
    (sin s / 2)^2 * parameterSecond (angularParameter s)

def leftThird (s : ℝ) : ℝ :=
  -(sin s / 2) * parameterFirst (angularParameter s) +
    3 * (cos s / 2) * (sin s / 2) * parameterSecond (angularParameter s) +
    (sin s / 2)^3 * parameterThird (angularParameter s)

def rightFirst (s : ℝ) : ℝ := -leftFirst (π-s)

theorem angularParameter_eq_cos (s : ℝ) : angularParameter s = (1-cos s)/2 := by
  unfold angularParameter
  rw [sin_sq_eq_half_sub, show 2*(s/2)=s by ring]
  ring

theorem one_sub_angularParameter (s : ℝ) :
    1 - angularParameter s = cos (s/2)^2 := by
  unfold angularParameter
  linarith [sin_sq_add_cos_sq (s/2)]

theorem angularParameter_reflect (s : ℝ) :
    angularParameter (π-s) = 1-angularParameter s := by
  rw [angularParameter_eq_cos, angularParameter_eq_cos, cos_pi_sub]
  ring

theorem angularParameter_hasDerivAt (s : ℝ) :
    HasDerivAt angularParameter (sin s / 2) s := by
  have h := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_cos s)).div_const 2
  simpa [← angularParameter_eq_cos] using h

private theorem angle_cos_pos {s : ℝ} (hs : s ∈ Ico (0 : ℝ) π) : 0 < cos (s/2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [hs.1, pi_pos], by linarith [hs.2]⟩

theorem angularParameter_mem {s : ℝ} (hs : s ∈ Ico (0 : ℝ) π) :
    angularParameter s ∈ Ico (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have h := pow_pos (angle_cos_pos hs) 2
  rw [← one_sub_angularParameter] at h
  exact sub_pos.mp h

theorem angularParameter_mem_open {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) :
    angularParameter s ∈ Ioo (0 : ℝ) 1 :=
  ⟨pow_pos (sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2, pi_pos])) 2,
    (angularParameter_mem ⟨hs.1.le, hs.2⟩).2⟩

private theorem angularParameter_norm_lt_one {s : ℝ} (hs : s ∈ Ico (0 : ℝ) π) :
    ‖angularParameter s‖ < 1 := by
  have h := angularParameter_mem hs
  simpa [Real.norm_of_nonneg h.1] using h.2

theorem angularParameter_sin_sq (s : ℝ) :
    (sin s/2)^2 = angularParameter s * (1-angularParameter s) := by
  rw [angularParameter_eq_cos]
  nlinarith only [sin_sq_add_cos_sq s]

theorem leftMode_zero : leftMode 0 = 1 := by
  rw [leftMode, show angularParameter 0 = 0 by simp [angularParameter],
    hypergeometricF_regular_series]
  rw [tsum_eq_single 0]
  · simp [regularCoefficient_zero]
  · intro n hn
    simp [zero_pow hn]

theorem leftMode_hasDerivAt {s : ℝ} (hs : s ∈ Ico (0 : ℝ) π) :
    HasDerivAt leftMode (leftFirst s) s := by
  have h := (parameter_hasDerivAt (angularParameter_norm_lt_one hs)).comp s
    (angularParameter_hasDerivAt s)
  change HasDerivAt leftMode _ s at h
  exact h.congr_deriv (mul_comm _ _)

theorem leftFirst_hasDerivAt {s : ℝ} (hs : s ∈ Ico (0 : ℝ) π) :
    HasDerivAt leftFirst (leftSecond s) s := by
  have hp := (parameterFirst_hasDerivAt (angularParameter_norm_lt_one hs)).comp s
    (angularParameter_hasDerivAt s)
  have h := ((hasDerivAt_sin s).div_const 2).mul hp
  change HasDerivAt leftFirst _ s at h
  apply h.congr_deriv
  simp only [leftSecond, Function.comp_apply]
  ring

theorem leftSecond_hasDerivAt {s : ℝ} (hs : s ∈ Ico (0 : ℝ) π) :
    HasDerivAt leftSecond (leftThird s) s := by
  have hp := (parameterFirst_hasDerivAt (angularParameter_norm_lt_one hs)).comp s
    (angularParameter_hasDerivAt s)
  have hp' := (parameterSecond_hasDerivAt (angularParameter_norm_lt_one hs)).comp s
    (angularParameter_hasDerivAt s)
  have h := (((hasDerivAt_cos s).div_const 2).mul hp).add
    ((((hasDerivAt_sin s).div_const 2).pow 2).mul hp')
  change HasDerivAt leftSecond _ s at h
  apply h.congr_deriv
  simp only [leftThird, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    Pi.pow_apply]
  ring

theorem rightMode_hasDerivAt {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) π) :
    HasDerivAt rightMode (rightFirst s) s := by
  have hs' : π-s ∈ Ico (0 : ℝ) π := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
  have h := (leftMode_hasDerivAt hs').comp s
    ((hasDerivAt_const s π).sub (hasDerivAt_id s))
  change HasDerivAt rightMode _ s at h
  apply h.congr_deriv
  simp [rightFirst]

theorem rightFirst_hasDerivAt {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) π) :
    HasDerivAt rightFirst (leftSecond (π-s)) s := by
  have hs' : π-s ∈ Ico (0 : ℝ) π := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
  have h := ((leftFirst_hasDerivAt hs').comp s
    ((hasDerivAt_const s π).sub (hasDerivAt_id s))).neg
  change HasDerivAt rightFirst _ s at h
  apply h.congr_deriv
  simp

theorem left_flux_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) :
    HasDerivAt (fun y => sin y * leftFirst y) ((1/4) * sin s * leftMode s) s := by
  have h := (hasDerivAt_sin s).mul (leftFirst_hasDerivAt ⟨hs.1.le, hs.2⟩)
  have he := F_differential_equation_series (angularParameter_norm_lt_one ⟨hs.1.le, hs.2⟩)
  change angularParameter s * (1-angularParameter s) * parameterSecond (angularParameter s) +
    (1-2*angularParameter s) * parameterFirst (angularParameter s) -
    (1/4)*leftMode s = 0 at he
  rw [← angularParameter_sin_sq, angularParameter_eq_cos s] at he
  apply h.congr_deriv
  simp only [leftFirst, leftSecond, angularParameter_eq_cos]
  linear_combination sin s * he

theorem right_flux_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) :
    HasDerivAt (fun y => sin y * rightFirst y) ((1/4) * sin s * rightMode s) s := by
  have hs' : π-s ∈ Ioo (0 : ℝ) π := ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
  have h := ((left_flux_hasDerivAt hs').comp s
    ((hasDerivAt_const s π).sub (hasDerivAt_id s))).neg
  convert h using 1
  · funext y
    simp [Function.comp_apply, rightFirst, sin_pi_sub]
  · simp [rightMode, sin_pi_sub]

theorem leftMode_sin_sec_bounds {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) :
    1+(1/4)*log ((cos (s/2))⁻¹ ^ 2) ≤ leftMode s ∧
    leftMode s ≤ 1+(1/π)*log ((cos (s/2))⁻¹ ^ 2) ∧
    0 ≤ leftFirst s ∧ leftFirst s ≤ (1/π) * tan (s/2) := by
  have hp := angularParameter_mem ⟨hs.1.le, hs.2⟩
  have hc := angle_cos_pos ⟨hs.1.le, hs.2⟩
  have hsin := sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hlog : log ((cos (s/2))⁻¹ ^ 2) = -log (1-angularParameter s) := by
    rw [inv_pow, log_inv, one_sub_angularParameter]
  obtain ⟨hlo, hhi⟩ := parameter_value_bounds hp
  obtain ⟨hpos, hbound, _⟩ := parameter_derivative_bounds hp
  refine ⟨?_, ?_, mul_nonneg (by positivity) hpos, ?_⟩
  · rw [hlog, leftMode]
    linarith only [hlo]
  · rw [hlog, leftMode]
    linarith only [hhi]
  · calc
      _ ≤ sin s / 2 * ((1/π)/(1-angularParameter s)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by
        rw [one_sub_angularParameter, tan_eq_sin_div_cos,
          show sin s = 2*sin (s/2)*cos (s/2) by
            simpa only [show (2:ℝ)*(s/2)=s by ring] using sin_two_mul (s/2)]
        field_simp [hc.ne', pi_ne_zero]

theorem angular_wronskian {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) :
    sin s * (leftFirst s * rightMode s - leftMode s * rightFirst s) = 2/π := by
  have hW := periodRatio_weightedWronskian (angularParameter_mem_open hs)
  change angularParameter s * (1-angularParameter s) *
    (hypergeometricF (angularParameter s) * (-π * parameterFirst (1-angularParameter s)) -
      (π*hypergeometricF (1-angularParameter s)) * parameterFirst (angularParameter s)) = -1 at hW
  have hf : sin s * (sin s/2) = 2*angularParameter s*(1-angularParameter s) := by
    linear_combination 2 * angularParameter_sin_sq s
  simp only [leftMode, rightMode, rightFirst, leftFirst, angularParameter_reflect, sin_pi_sub]
  calc
    _ = (sin s * (sin s/2)) *
        (parameterFirst (angularParameter s) * hypergeometricF (1-angularParameter s) +
          hypergeometricF (angularParameter s) * parameterFirst (1-angularParameter s)) := by ring
    _ = _ := by
      rw [hf]
      apply (eq_div_iff pi_ne_zero).mpr
      linear_combination -2 * hW

end
end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
