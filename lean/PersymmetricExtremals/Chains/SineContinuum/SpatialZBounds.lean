import PersymmetricExtremals.Chains.SineContinuum.SpatialProfileIntegrals

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory StringMeasure
open scoped Topology

noncomputable section

private def spatialZAnalytic (p : ℝ) : ℝ :=
  spatialWeight p*((π/4)*hypergeometricF p*hypergeometricF (1-p))^2

private theorem spatialZAnalytic_reflect (p : ℝ) : spatialZAnalytic (1-p)=spatialZAnalytic p := by
  simp only [spatialZAnalytic,spatialWeight_reflect,sub_sub_cancel]
  ring

private theorem spatialZAnalytic_left_limit : Tendsto spatialZAnalytic (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hS : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [sqrt_zero] using (continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hLog : Tendsto (fun p : ℝ => sqrt p*log p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [sqrt_eq_rpow,mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/2))
  have hLog₄ : Tendsto (fun p : ℝ => p^(1/4:ℝ)*log p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_comm] using (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/4))
  have hP := (hS.sub (hLog.const_mul (2/π))).add ((hLog₄.pow 2).const_mul (1/π^2))
  have hF := (F_derivative_series (p := 0) (by norm_num)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hBound := ((hF.const_mul (π/4)).pow 2).mul hP
  simp only [mul_zero,sub_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] at hBound
  apply squeeze_zero' _ _ hBound
  · exact Filter.Eventually.of_forall fun p => mul_nonneg (sqrt_nonneg _) (sq_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with p hp
    have hR := hypergeometricF_pos (Ioo_subset_Ico_self (reflect_mem hp))
    have hU := (LegendreForm.parameter_value_bounds (Ioo_subset_Ico_self (reflect_mem hp))).2
    rw [sub_sub_cancel] at hU
    have hw : spatialWeight p≤sqrt p :=
      sqrt_le_sqrt (mul_le_of_le_one_right hp.1.le (sub_le_self 1 hp.1.le))
    have hpow : (p^(1/4:ℝ))^2=sqrt p := by
      rw [← Real.rpow_two,← Real.rpow_mul hp.1.le,sqrt_eq_rpow]
      norm_num
    calc
      _ = ((π/4)*hypergeometricF p)^2*(spatialWeight p*hypergeometricF (1-p)^2) := by
        unfold spatialZAnalytic
        ring
      _ ≤ ((π/4)*hypergeometricF p)^2*(sqrt p*(1-(1/π)*log p)^2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hw (pow_le_pow_left₀ hR.le hU 2) (sq_nonneg _) (sqrt_nonneg _)) (sq_nonneg _)
      _ = _ := by
        rw [mul_pow (p^(1/4:ℝ)) (log p),hpow]
        ring

private theorem spatialZAnalytic_right_limit : Tendsto spatialZAnalytic (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hR : Tendsto (fun p : ℝ => 1-p) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Continuous (fun p : ℝ => 1-p) := continuous_const.sub continuous_id
      simpa only [sub_self] using (h.continuousAt (x := (1:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact sub_pos.mpr (show p<1 from hp)
  exact (spatialZAnalytic_left_limit.comp hR).congr' (Filter.Eventually.of_forall spatialZAnalytic_reflect)

private theorem spatialZAnalytic_continuousOn : ContinuousOn spatialZAnalytic (Icc (0:ℝ) 1) := by
  apply continuousOn_interval_of_zero_endpoints
  · intro p hp
    apply ContinuousAt.continuousWithinAt
    have hw : Continuous spatialWeight := by unfold spatialWeight; fun_prop
    have hF := (regularSolution.hasDerivAt_value p hp).continuousAt
    have hR := ((regularSolution.hasDerivAt_value (1-p) (reflect_mem hp)).comp p
      ((hasDerivAt_id p).const_sub 1)).continuousAt
    exact hw.continuousAt.mul (((hF.const_mul (π/4)).mul hR).pow 2)
  · simp [spatialZAnalytic,spatialWeight]
  · simp [spatialZAnalytic,spatialWeight]
  · exact spatialZAnalytic_left_limit
  · exact spatialZAnalytic_right_limit

private theorem spatialZ_analytic (p : UnitPoint) : spatialZ p=spatialZAnalytic p := by
  rw [spatialZ,spatialCanonicalDiagonal]
  rfl

theorem spatialZ_measurable : Measurable spatialZ := by
  have h : Continuous (fun p : UnitPoint => spatialZAnalytic p) :=
    continuousOn_iff_continuous_domRestrict.mp (spatialZAnalytic_continuousOn.mono Ioo_subset_Icc_self)
  rw [funext spatialZ_analytic]
  exact h.measurable

theorem spatialZ_bound : ∃ C : ℝ, ∀ p : UnitPoint, ‖spatialZ p‖≤C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn spatialZAnalytic_continuousOn.norm).bddAbove
  refine ⟨C,fun p => ?_⟩
  rw [spatialZ_analytic]
  exact hC ⟨p,Ioo_subset_Icc_self p.property,rfl⟩

theorem spatialZ_integrable (μ : Measure UnitPoint) [IsFiniteMeasure μ] : Integrable spatialZ μ := by
  obtain ⟨C,hC⟩ := spatialZ_bound
  exact (integrable_const C).mono' spatialZ_measurable.aestronglyMeasurable (ae_of_all _ hC)

end
end PersymmetricExtremals.Chains.SineContinuum
