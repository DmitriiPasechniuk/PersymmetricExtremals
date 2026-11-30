import PersymmetricExtremals.Chains.SineContinuum.ShiftedLegendreDerivativeBound

namespace PersymmetricExtremals.Chains.SineContinuum

open Real MeasureTheory Set
open scoped Interval
noncomputable section

/-- A second integration by parts between the cutoff and the regular endpoint.
  The three terms on the right control the cutoff boundary and the remaining
  integral of the derivative of the weighted flux. -/
theorem shiftedLegendre_cutoff_bound (j : ℕ) {e : ℝ} (he : e ∈ Ioo (0:ℝ) 1)
    {G H F : ℝ → ℝ} (hG : ContinuousOn G (Icc e 1)) (hH : ContinuousOn H (Icc e 1))
    (hG' : ∀ v ∈ Ioo e 1, DifferentiableAt ℝ G v)
    (hH' : ∀ v ∈ Ioo e 1, HasDerivAt H (F v) v)
    (hFlux : ∀ v ∈ Ioo e 1, H v=v*(1-v)*deriv G v)
    (hH1 : H 1=0) (hFin : IntervalIntegrable F volume e 1) :
    ((j:ℝ)*(j+1))*|∫ v in e..1, G v*legendreValue j v| ≤
      2*((j:ℝ)*(j+1))*e*|G e| +|H e| +(∫ v in e..1, |F v|) := by
  let L := legendreValue j
  let M : ℝ := (j:ℝ)*(j+1)
  let Q := shiftedLegendreFlux j
  let W (v : ℝ) := G v*Q v-H v*L v
  have hm : 0≤M := by unfold M; positivity
  have hL : Continuous L := (shifted j).continuous
  have hQ : Continuous Q := shiftedLegendreFlux_continuous j
  have hW : ContinuousOn W (Icc e 1) := (hG.mul hQ.continuousOn).sub (hH.mul hL.continuousOn)
  have hW' (v : ℝ) (hv : v ∈ Ioo e 1) : HasDerivAt W (-M*(G v*L v)-F v*L v) v := by
    have h := ((hG' v hv).hasDerivAt.mul (shiftedLegendreFlux_hasDerivAt j v)).sub
      ((hH' v hv).mul ((shifted j).hasDerivAt v))
    apply h.congr_deriv
    change deriv G v*Q v+G v*(-M*L v)-(F v*L v+H v*(shifted j).derivative.eval v)=_
    rw [hFlux v hv]
    unfold Q shiftedLegendreFlux
    ring
  have hFI : IntervalIntegrable (fun v => F v*L v) volume e 1 := hFin.mul_continuousOn hL.continuousOn
  have hGI : IntervalIntegrable (fun v => -M*(G v*L v)) volume e 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le he.2.le]
    exact (hG.mul hL.continuousOn).const_mul _
  have hW1 : W 1=0 := by simp [W,Q,shiftedLegendreFlux,hH1]
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.2.le hW hW' (hGI.sub hFI)
  rw [hW1,zero_sub,intervalIntegral.integral_sub hGI hFI,intervalIntegral.integral_const_mul] at hEq
  have heq : M*(∫ v in e..1, G v*L v)=W e-(∫ v in e..1, F v*L v) := by linarith only [hEq]
  have hQe : |Q e| ≤ 2*M*e := by
    have hD : (shifted j).derivative.eval e=deriv L e := ((shifted j).hasDerivAt e).deriv.symm
    have h0 : 0≤e*(1-e) := mul_nonneg he.1.le (sub_nonneg.mpr he.2.le)
    unfold Q shiftedLegendreFlux
    rw [abs_mul,abs_of_nonneg h0,hD]
    calc
      _ ≤ (e*(1-e))*(2*M) := mul_le_mul_of_nonneg_left (shiftedLegendre_derivative_bound j he) h0
      _ ≤ (e*1)*(2*M) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [he.1]) he.1.le) (by positivity)
      _ = _ := by ring
  have hWe : |W e| ≤ 2*M*e*|G e| +|H e| := by
    unfold W
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul]
    have hLe : |L e|≤1 := by
      rw [← Real.norm_eq_abs]
      exact spatialNormal_legendre_norm_le_one j (Ioo_subset_Icc_self he)
    exact add_le_add ((mul_le_mul_of_nonneg_left hQe (abs_nonneg _)).trans_eq (by ring))
      ((mul_le_mul_of_nonneg_left hLe (abs_nonneg _)).trans_eq (by ring))
  have hI : |∫ v in e..1, F v*L v|≤∫ v in e..1, |F v| := by
    refine (intervalIntegral.abs_integral_le_integral_abs he.2.le).trans ?_
    refine intervalIntegral.integral_mono_on he.2.le hFI.abs hFin.abs ?_
    intro v hv
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact spatialNormal_legendre_norm_le_one j ⟨he.1.le.trans hv.1,hv.2⟩
  change M*|∫ v in e..1, G v*L v| ≤ 2*M*e*|G e| +|H e| +(∫ v in e..1, |F v|)
  calc
    _ = |M*(∫ v in e..1, G v*L v)| := by rw [abs_mul,abs_of_nonneg hm]
    _ = |W e-(∫ v in e..1, F v*L v)| := by rw [heq]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hWe hI)

end
end PersymmetricExtremals.Chains.SineContinuum
