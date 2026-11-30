import PersymmetricExtremals.Chains.SineContinuum.AxisKernelIntegrated

/-! Integrability of the shifted sign kernel and its negative-part correction. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set

theorem axisXi_eq_shifted_add_negative (u : ℝ) :
    axisXi u = axisXiOne u+2*axisRDerivNegative u := by
  unfold axisXi axisXiOne axisRDerivNegative
  by_cases h : 0 ≤ deriv axisR u
  · rw [max_eq_left (by linarith),max_eq_right (neg_nonpos.mpr h),mul_zero,add_zero]
  · rw [max_eq_right (by linarith [le_of_not_ge h]),max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
    ring

private theorem axisR_negative_weighted_bound {u : ℝ} (hu : 0 < u) (hb : axisUB ≤ u) :
    axisATwo u*axisRDerivNegative u ≤ 10*axisTailT u^4 := by
  let s := axisPeriod u
  let t := axisTailT u
  let r := axisComplementNome u
  obtain ⟨hr,hy,ht,_⟩ := axis_complement_cutoff hu hb
  have hr₀ : 0 < r := exp_pos _
  obtain ⟨hP,hP',hP₁,hP₁',_,_,_⟩ := nome_complement_bounds hr₀ hr hy
  have ha : axisATwo u ≤ 2 := by
    rw [(axis_nome_modes hu).2.2.2.2.2.1]
    have h := pow_le_pow_left₀ (nomePi_pos hu).le hP' 2
    linarith only [h]
  have hRatio : nomePiOne r/nomePi r ≤ 1 := by
    apply (div_le_one (nomePi_pos hu)).2
    linarith only [hP,hP₁',hy]
  have hs : 0 < s := axisPeriod_pos hu
  have hπ : 1 ≤ π := by linarith [pi_gt_d2]
  have hst : s ≤ t := le_mul_of_one_le_left hs.le hπ
  have ht₁ : 1 ≤ t := by
    rw [axisPeriod_cutoff_identity] at ht
    change axisEllCutoff-2 ≤ t at ht
    linarith only [ht,axisEllCutoff_lower]
  have hS₄ : s^4 ≤ t^4 := pow_le_pow_left₀ hs.le hst 4
  have hS₃ : s^3 ≤ t^4 := (pow_le_pow_left₀ hs.le hst 3).trans (pow_le_pow_right₀ ht₁ (by decide))
  have hB : (nomePiOne r/nomePi r)*s^4+4*s^3/π ≤ 5*t^4 := by
    have h₁ := (mul_le_mul_of_nonneg_right hRatio (pow_nonneg hs.le 4)).trans_eq (one_mul _)
    have h₂ := div_le_self (by positivity : 0 ≤ 4*s^3) hπ
    linarith only [h₁,hS₄,h₂,hS₃]
  have hR : axisRDerivNegative u ≤ 5*t^4 := by
    calc
      _ ≤ axisATwo u/2*((nomePiOne r/nomePi r)*s^4+4*s^3/π) := axisR_negative_nome_bound hu hP₁.le
      _ ≤ 1*(5*t^4) := mul_le_mul_of_nonneg (by linarith only [ha]) hB
        (div_nonneg (axisA_pos hu).2.le two_pos.le) (by positivity)
      _ = _ := one_mul _
  exact (mul_le_mul_of_nonneg ha hR (axisA_pos hu).2.le (by positivity)).trans_eq (by ring)

theorem axisR_negative_D_integrable (n : ℕ) :
    IntegrableOn (fun u => axisRDerivNegative u*axisLegendreD n u) (Ioi 0) := by
  let S := Ioi axisUB
  let F (u : ℝ) := axisRDerivNegative u*axisLegendreD n u
  let G (t : ℝ) := (640*π)*(t^4*exp (-t))
  have hS : S ⊆ Ioi 0 := Ioi_subset_Ioi axisUB_pos.le
  have hW (k : ℕ) : ContinuousOn (axisLegendreW k) S := by
    exact (show ContinuousOn (axisLegendreMode k) S from fun u hu =>
      ((axisLegendreMode_secondOrder k u (hS hu)).1.continuousAt).continuousWithinAt).pow 2
  have hD : ContinuousOn (axisLegendreD n) S := (hW _).sub (hW _)
  have hR : Measurable axisRDerivNegative := ((measurable_deriv axisR).neg).max measurable_const
  have hF : AEStronglyMeasurable F (volume.restrict S) :=
    (hR.aemeasurable.mul (hD.aemeasurable measurableSet_Ioi)).aestronglyMeasurable
  have hI := (axisTailT_strictMonoOn.mono hS).injOn
  have hJ (u : ℝ) (hu : u ∈ S) : HasDerivWithinAt axisTailT (2/axisATwo u) S u :=
    (axisTailT_hasDerivAt (hS hu)).hasDerivWithinAt
  have hImg : axisTailT '' S ⊆ Ioi 0 := by
    rintro _ ⟨u,hu,rfl⟩
    exact mul_pos pi_pos (axisPeriod_pos (hS hu))
  have hG : IntegrableOn G (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((4:ℕ):ℝ)) (p := 1)
      (by norm_num) (by norm_num) (show (0:ℝ) < 1 by norm_num)
    exact (show IntegrableOn (fun t : ℝ => t^4*exp (-t)) (Ioi 0) from by
      simpa only [rpow_natCast,rpow_one,neg_one_mul] using h).const_mul _
  have hM := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hJ hI G).1
    (hG.mono_set hImg)
  have hMaj (u : ℝ) (hu : u ∈ S) : ‖F u‖ ≤ |2/axisATwo u| • G (axisTailT u) := by
    have hv := hS hu
    have ha := (axisA_pos hv).2
    have hDn := (axisLegendreD_pos n hv).le
    have hWn : axisLegendreD n u ≤ axisLegendreW n u := sub_le_self _ (sq_nonneg _)
    have hRneg : 0 ≤ axisRDerivNegative u := le_max_right _ _
    have hF₀ : 0 ≤ F u := mul_nonneg hRneg hDn
    rw [Real.norm_of_nonneg hF₀,abs_of_pos (div_pos two_pos ha),smul_eq_mul]
    apply (mul_le_mul_iff_of_pos_left ha).1
    calc
      _ = (axisATwo u*axisRDerivNegative u)*axisLegendreD n u := by dsimp [F]; ring
      _ ≤ (10*axisTailT u^4)*(128*π*exp (-axisTailT u)) :=
        mul_le_mul_of_nonneg (axisR_negative_weighted_bound hv hu.le)
          (hWn.trans (axisLegendreW_large_nome_bound n hv hu.le)) (mul_nonneg ha.le hRneg) (by positivity)
      _ = _ := by dsimp [G]; field_simp [ha.ne']; ring
  have hLarge : IntegrableOn F S := hM.mono' hF ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hMaj))
  have hSmall : IntegrableOn F (Ioc 0 axisUB) := by
    have hz : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Ioc 0 axisUB) (volume : Measure ℝ) := integrableOn_zero
    have he : EqOn (fun _ : ℝ => (0:ℝ)) F (Ioc 0 axisUB) := by
      intro u hu
      change 0 = axisRDerivNegative u*axisLegendreD n u
      unfold axisRDerivNegative
      rw [max_eq_right (neg_nonpos.mpr (axisR_nonneg_to_uB hu.1 hu.2)),zero_mul]
    exact hz.congr_fun he measurableSet_Ioc
  rw [← Ioc_union_Ioi_eq_Ioi axisUB_pos.le]
  exact hSmall.union hLarge

theorem axisXiOne_D_integrable (n : ℕ) :
    IntegrableOn (fun u => axisXiOne u*axisLegendreD n u) (Ioi 0) := by
  refine ((axisIntegratedKernel_integrable n).sub ((axisR_negative_D_integrable n).const_mul 2)).congr_fun
    ?_ measurableSet_Ioi
  intro u _
  change axisXi u*axisLegendreD n u-2*(axisRDerivNegative u*axisLegendreD n u) = _
  rw [axisXi_eq_shifted_add_negative]
  ring

theorem axisIntegratedKernel_shifted_identity (n : ℕ) :
    axisIntegratedKernel n = (∫ u in Ioi (0:ℝ), axisXiOne u*axisLegendreD n u)+
      2*(∫ u in Ioi (0:ℝ), axisRDerivNegative u*axisLegendreD n u) := by
  unfold axisIntegratedKernel
  have h : EqOn (fun u => axisXi u*axisLegendreD n u)
      (fun u => axisXiOne u*axisLegendreD n u+2*(axisRDerivNegative u*axisLegendreD n u)) (Ioi 0) := by
    intro u _
    dsimp only
    rw [axisXi_eq_shifted_add_negative]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h,
    integral_add (axisXiOne_D_integrable n) ((axisR_negative_D_integrable n).const_mul 2),integral_const_mul]

theorem axisIntegratedKernel_three_correction :
    axisIntegratedKernel 3 = (∫ u in Ioi (0:ℝ), axisXiOne u*axisLegendreD 3 u)+2*axisKernelTail :=
  axisIntegratedKernel_shifted_identity 3

end

end PersymmetricExtremals.Chains.SineContinuum
