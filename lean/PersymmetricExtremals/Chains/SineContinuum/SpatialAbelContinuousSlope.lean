import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelSlopeBounds

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

/-- The Abel profile slope extended by its finite left limit at one. -/
def spatialAbelContinuousSlope (v : ℝ) : ℝ :=
  if v=1 then (spatialNormalProduct (1/2))^2/2-
    (1/4)*spatialNormalProduct (1/2)*deriv (deriv spatialNormalProduct) (1/2)
  else profileAbelPhiSlope v

theorem spatialAbelContinuousSlope_eq_deriv {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    spatialAbelContinuousSlope v=deriv profileAbelPhi v := by
  rw [spatialAbelContinuousSlope,ite_eq_right hv.2.ne,(profileAbelPhi_hasDerivAt hv).deriv]

private theorem spatialAbelPhiSlope_continuousAt {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    ContinuousAt profileAbelPhiSlope v := by
  let q := profileAbelParameter
  let r (s : ℝ) := 1-q s
  have hq : Continuous q := by unfold q profileAbelParameter; fun_prop
  have hr : Continuous r := continuous_const.sub hq
  have hmem := spatialAbelParameter_mem hv
  have ha : q v∈Ioo (0:ℝ) 1 := ⟨hmem.1,hmem.2.trans (by norm_num)⟩
  have hb : r v∈Ioo (0:ℝ) 1 := reflect_mem ha
  have han : ‖q v‖<1 := by rw [Real.norm_of_nonneg ha.1.le]; exact ha.2
  have hbn : ‖r v‖<1 := by rw [Real.norm_of_nonneg hb.1.le]; exact hb.2
  have hF := (spatialNormalF₁_hasDerivAt ha).continuousAt.comp hq.continuousAt
  have hG := (spatialNormalF₁_hasDerivAt hb).continuousAt.comp hr.continuousAt
  have hD := (LegendreForm.parameterFirst_hasDerivAt han).continuousAt.comp hq.continuousAt
  have hE := (LegendreForm.parameterFirst_hasDerivAt hbn).continuousAt.comp hr.continuousAt
  have hS := continuous_sqrt.continuousAt (x := v)
  have hT : ContinuousAt (fun s : ℝ => sqrt (1-s)) v := (continuous_sqrt.comp
    (continuous_const.sub continuous_id)).continuousAt
  have hP : 2*sqrt v≠0 := (mul_pos (by norm_num) (sqrt_pos.2 hv.1)).ne'
  have hQ : 2*sqrt (1-v)≠0 := (mul_pos (by norm_num) (sqrt_pos.2 (sub_pos.mpr hv.2))).ne'
  exact ((((hF.pow 2).mul (hG.pow 2)).div (hS.const_mul 2) hP).add
    ((((hS.mul hF).mul hD).mul (hG.pow 2)).div (hT.const_mul 2) hQ)).sub
      ((((hS.mul (hF.pow 2)).mul hG).mul hE).div (hT.const_mul 2) hQ)

/-- Continuity of the extended slope at every positive parameter in the Abel interval. -/
theorem spatialAbelContinuousSlope_continuousOn :
    ContinuousOn spatialAbelContinuousSlope (Ioc (0:ℝ) 1) := by
  intro v hv
  rcases hv.2.eq_or_lt with rfl|h
  · have e : Ioc (0:ℝ) 1=insert 1 (Ioo 0 1) := by
      ext s
      simp only [mem_Ioc,mem_insert_iff,mem_Ioo]
      constructor
      · rintro ⟨h0,h1⟩
        exact h1.eq_or_lt.elim Or.inl (fun hlt => Or.inr ⟨h0,hlt⟩)
      · rintro (rfl|⟨h0,h1⟩)
        · norm_num
        · exact ⟨h0,h1.le⟩
    rw [e,continuousWithinAt_insert_self]
    apply ContinuousWithinAt.mono _ Ioo_subset_Iio_self
    have h : spatialAbelContinuousSlope 1=(spatialNormalProduct (1/2))^2/2-
        (1/4)*spatialNormalProduct (1/2)*deriv (deriv spatialNormalProduct) (1/2) := by
      simp [spatialAbelContinuousSlope]
    change Tendsto spatialAbelContinuousSlope (𝓝[<] (1:ℝ)) (𝓝 (spatialAbelContinuousSlope 1))
    rw [h]
    apply spatialAbelPhiSlope_right_limit.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hlt : s<1 := hs
    rw [spatialAbelContinuousSlope,ite_eq_right hlt.ne]
  · have hv' : v∈Ioo (0:ℝ) 1 := ⟨hv.1,h⟩
    apply ContinuousAt.continuousWithinAt
    refine (spatialAbelPhiSlope_continuousAt hv').congr ?_
    exact eventually_of_mem (isOpen_Ioo.mem_nhds hv') fun _ hs => by
      rw [spatialAbelContinuousSlope,ite_eq_right hs.2.ne]

/-- A uniform power envelope for the extended slope near zero. -/
theorem spatialAbelContinuousSlope_power_bound :
    ∃ B : ℝ, 0≤B ∧ ∀ v∈Ioc (0:ℝ) 1, ‖spatialAbelContinuousSlope v‖≤B*v^(-(3/4):ℝ) := by
  have hC : ContinuousOn spatialAbelContinuousSlope (Icc (1/2:ℝ) 1) :=
    spatialAbelContinuousSlope_continuousOn.mono fun _ hv => ⟨(by norm_num : (0:ℝ)<1/2).trans_le hv.1,hv.2⟩
  obtain ⟨A,hA⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1
    (isCompact_Icc.image_of_continuousOn hC).isBounded
  let B := max A (252*81)
  have hB : 0≤B := (by norm_num : (0:ℝ)≤252*81).trans (le_max_right _ _)
  refine ⟨B,hB,?_⟩
  intro v hv
  by_cases half : v≤1/2
  · have hv' : v∈Ioo (0:ℝ) 1 := ⟨hv.1,half.trans_lt (by norm_num)⟩
    rw [spatialAbelContinuousSlope,ite_eq_right hv'.2.ne]
    calc
      _ ≤ 252*(1-log v)^2/sqrt v := spatialAbelSlope_log_bound hv' half
      _ ≤ 252*(81*v^(-(1/4):ℝ))/sqrt v := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (period_log_square_majorant hv') (by norm_num)) (sqrt_nonneg _)
      _ = (252*81)*v^(-(3/4):ℝ) := by
        rw [sqrt_eq_rpow]
        calc
          _ = (252*81)*(v^(-(1/4):ℝ)/v^(1/2:ℝ)) := by ring
          _ = _ := by rw [← rpow_sub hv'.1,show -(1/4:ℝ)-1/2=-(3/4:ℝ) by norm_num]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hv.1.le _)
  · have h := hA (mem_image_of_mem spatialAbelContinuousSlope
      (show v∈Icc (1/2:ℝ) 1 from ⟨le_of_not_ge half,hv.2⟩))
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,← Real.norm_eq_abs] at h
    have hV : 1≤v^(-(3/4):ℝ) := by
      rw [rpow_neg hv.1.le]
      exact (one_le_inv₀ (rpow_pos_of_pos hv.1 _)).2 (rpow_le_one hv.1.le hv.2 (by norm_num))
    exact h.trans ((le_max_left _ _).trans (le_mul_of_one_le_right hB hV))

/-- Integrability of the envelope used in the rescaled Abel convolution. -/
theorem spatialAbel_beta_envelope_integrable :
    IntegrableOn (fun t : ℝ => t^(-(3/4):ℝ)/sqrt (1-t)) (Ioo (0:ℝ) 1) volume := by
  have h := Complex.betaIntegral_convergent
    (u := (1:ℂ)/4) (v := (1:ℂ)/2) (by norm_num [Complex.div_re]) (by norm_num [Complex.div_re])
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  apply h.norm.congr_uIoo
  rw [uIoo_of_le zero_le_one]
  intro t ht
  change ‖(t:ℂ)^((1:ℂ)/4-1)*(1-(t:ℂ))^((1:ℂ)/2-1)‖= _
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht.1,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2)]
  norm_num [Complex.sub_re,Complex.div_re]
  simp only [rpow_neg (sub_nonneg.mpr ht.2.le),sqrt_eq_rpow,div_eq_mul_inv]

end
end PersymmetricExtremals.Chains.SineContinuum
