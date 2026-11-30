import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalSingleMode
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalLegendreBound

namespace PersymmetricExtremals.Chains.SineContinuum

open Real MeasureTheory Set Polynomial
open scoped Interval

noncomputable section

/-- The weighted derivative of the shifted Legendre polynomial. -/
def shiftedLegendreFlux (j : ℕ) (v : ℝ) : ℝ := v*(1-v)*(shifted j).derivative.eval v

theorem shiftedLegendreFlux_continuous (j : ℕ) : Continuous (shiftedLegendreFlux j) :=
  (continuous_id.mul (continuous_const.sub continuous_id)).mul (shifted j).derivative.continuous

theorem shiftedLegendreFlux_hasDerivAt (j : ℕ) (v : ℝ) :
    HasDerivAt (shiftedLegendreFlux j) (-((j:ℝ)*(j+1))*legendreValue j v) v := by
  have h := ((hasDerivAt_id v).mul ((hasDerivAt_id v).const_sub (1:ℝ))).mul
    ((shifted j).derivative.hasDerivAt v)
  apply h.congr_deriv
  unfold legendreValue
  simp only [Pi.mul_apply,id_eq]
  linear_combination shifted_ode j v

/-- The flux equation and the two zero boundary fluxes give a uniform
  derivative bound for the shifted Legendre mode. -/
theorem shiftedLegendre_derivative_bound (j : ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    |deriv (legendreValue j) p| ≤ 2*((j:ℝ)*(j+1)) := by
  let L := legendreValue j
  let D (v : ℝ) := (shifted j).derivative.eval v
  let M : ℝ := (j:ℝ)*(j+1)
  let Q := shiftedLegendreFlux j
  have hm : 0≤M := by unfold M; positivity
  have hL : Continuous L := (shifted j).continuous
  have hQ : Continuous Q := shiftedLegendreFlux_continuous j
  have hQ' (v : ℝ) : HasDerivAt Q (-M*L v) v := shiftedLegendreFlux_hasDerivAt j v
  have hInt {a b : ℝ} (hab : a≤b) (ha : 0≤a) (hb : b≤1) : |Q b-Q a|≤M*(b-a) := by
    have hI : IntervalIntegrable (fun v => -M*L v) volume a b := (hL.const_mul (-M)).intervalIntegrable a b
    have hEq : (∫ v in a..b, -M*L v)=Q b-Q a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hQ.continuousOn
        (fun v _ => hQ' v) hI
    rw [← hEq]
    calc
      _ ≤ ∫ v in a..b, |-M*L v| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _ in a..b, M := intervalIntegral.integral_mono_on hab hI.abs intervalIntegrable_const (by
        intro v hv
        rw [abs_mul,abs_neg,abs_of_nonneg hm]
        apply mul_le_of_le_one_right hm
        rw [← Real.norm_eq_abs]
        exact spatialNormal_legendre_norm_le_one j ⟨ha.trans hv.1,hv.2.trans hb⟩)
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  have hQ0 : Q 0=0 := by simp [Q,shiftedLegendreFlux]
  have hQ1 : Q 1=0 := by simp [Q,shiftedLegendreFlux]
  have hp' : 0 < 1-p := sub_pos.mpr hp.2
  have hD : deriv L p=D p := ((shifted j).hasDerivAt p).deriv
  change |deriv L p|≤2*M
  rw [hD]
  have hW : 0<p*(1-p) := mul_pos hp.1 hp'
  have hLeft : p*(1-p)*|D p|≤M*p := by
    have h := hInt hp.1.le le_rfl hp.2.le
    simp only [hQ0,sub_zero] at h
    simpa only [Q,shiftedLegendreFlux,D,abs_mul,abs_of_pos hW] using h
  have hRight : p*(1-p)*|D p|≤M*(1-p) := by
    have h := hInt hp.2.le hp.1.le le_rfl
    rw [hQ1,zero_sub,abs_neg] at h
    simpa only [Q,shiftedLegendreFlux,D,abs_mul,abs_of_pos hW] using h
  by_cases hl : p≤1/2
  · calc
      _ ≤ (M*p)/(p*(1-p)) := (le_div_iff₀ hW).2 (by simpa only [mul_comm |D p|] using hLeft)
      _ = M/(1-p) := by field_simp [hp.1.ne',hp'.ne']
      _ ≤ M/(1/2) := div_le_div_of_nonneg_left hm (by norm_num) (by linarith only [hl])
      _ = _ := by ring
  · calc
      _ ≤ (M*(1-p))/(p*(1-p)) := (le_div_iff₀ hW).2 (by simpa only [mul_comm |D p|] using hRight)
      _ = M/p := by field_simp [hp.1.ne',hp'.ne']
      _ ≤ M/(1/2) := div_le_div_of_nonneg_left hm (by norm_num) (le_of_not_ge hl)
      _ = _ := by ring

end
end PersymmetricExtremals.Chains.SineContinuum
