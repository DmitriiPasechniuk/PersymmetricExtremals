import PersymmetricExtremals.Chains.SineContinuum.AxisKernelXiNomeBounds

/-! Absolute convergence of the integrated sign kernel. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set

def axisIntegratedKernel (n : ℕ) : ℝ := ∫ u in Ioi (0:ℝ), axisXi u*axisLegendreD n u

private theorem axisIntegratedKernel_measurable (n : ℕ) :
    AEStronglyMeasurable (fun u => axisXi u*axisLegendreD n u) (volume.restrict (Ioi (0:ℝ))) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hA₁ : ContinuousOn axisAOne (Ioi 0) := fun u hu =>
    ((axisSquare_differentiable₃ axisPsiOne_secondOrder u hu).1.continuousAt).continuousWithinAt
  have hA₂ : ContinuousOn axisATwo (Ioi 0) := fun u hu =>
    ((axisSquare_differentiable₃ axisPsiTwo_secondOrder u hu).1.continuousAt).continuousWithinAt
  have hR : ContinuousOn axisR (Ioi 0) := ((hA₁.mul hA₂).sub (hA₁.pow 2)).div_const 4
  have hRm : AEMeasurable axisR μ := hR.aemeasurable measurableSet_Ioi
  have hS : Measurable sinh := continuous_sinh.measurable
  have hC : Measurable cosh := continuous_cosh.measurable
  have hV : AEMeasurable (axisThirdOrder axisR) μ := by
    unfold axisThirdOrder
    exact (((measurable_deriv _).aemeasurable).add
      (((measurable_deriv axisR).div (hS.pow_const 2)).aemeasurable)).sub
      ((hC.aemeasurable.mul hRm).div (hS.pow_const 3).aemeasurable)
  have hXi : AEMeasurable axisXi μ := by
    change AEMeasurable (fun u => axisXi u) μ
    simp_rw [axisXi_eq_zero_add]
    exact hV.neg.add ((measurable_const.mul ((measurable_deriv axisR).max measurable_const)).aemeasurable)
  have hW (k : ℕ) : ContinuousOn (axisLegendreW k) (Ioi 0) := by
    have hMode : ContinuousOn (axisLegendreMode k) (Ioi 0) :=
      fun u hu => ((axisLegendreMode_secondOrder k u hu).1.continuousAt).continuousWithinAt
    exact hMode.pow 2
  have hD : ContinuousOn (axisLegendreD n) (Ioi 0) := (hW _).sub (hW _)
  exact (hXi.mul (hD.aemeasurable measurableSet_Ioi)).aestronglyMeasurable

private theorem axisLegendreD_le_W (n : ℕ) (u : ℝ) : axisLegendreD n u ≤ axisLegendreW n u := by
  unfold axisLegendreD axisLegendreW
  exact sub_le_self _ (sq_nonneg _)

private theorem integral_nome_majorant {S : Set ℝ} {f φ J : ℝ → ℝ} {C β : ℝ}
    (hS : MeasurableSet S) (hm : AEStronglyMeasurable f (volume.restrict S))
    (hβ : 0 < β) (hφ : ∀ u ∈ S, HasDerivWithinAt φ (J u) S u) (hInj : InjOn φ S)
    (hImg : φ '' S ⊆ Ioi 0)
    (hMaj : ∀ u ∈ S, ‖f u‖ ≤ |J u| * (C*(φ u^4*exp (-β*φ u)))) : IntegrableOn f S := by
  let G (t : ℝ) := C*(t^4*exp (-β*t))
  have hG : IntegrableOn G (Ioi (0:ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((4:ℕ):ℝ)) (p := 1) (by norm_num) (by norm_num) hβ
    exact (show IntegrableOn (fun t : ℝ => t^4*exp (-β*t)) (Ioi 0) from by
      simpa only [rpow_natCast,rpow_one] using h).const_mul _
  have hM := (integrableOn_image_iff_integrableOn_abs_deriv_smul hS hφ hInj G).1 (hG.mono_set hImg)
  have hM' : IntegrableOn (fun u => |J u| * G (φ u)) S := by simpa only [smul_eq_mul] using hM
  exact hM'.mono' hm ((ae_restrict_iff' hS).2 (ae_of_all _ hMaj))

private theorem axisIntegratedKernel_small (n : ℕ) :
    IntegrableOn (fun u => axisXi u*axisLegendreD n u) (Ioc 0 axisUB) := by
  let S := Ioc (0:ℝ) axisUB
  let C := 8192*(1+axisUB+1/2)^2
  have hS : S ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hI := (axisEll_strictAntiOn.mono hS).injOn
  have hD (u : ℝ) (hu : u ∈ S) : HasDerivWithinAt axisEll (-2/axisAOne u) S u :=
    (axisEll_hasDerivAt hu.1).hasDerivWithinAt
  have hImg : axisEll '' S ⊆ Ioi 0 := by
    rintro _ ⟨u,hu,rfl⟩
    exact axisEll_pos hu.1
  refine integral_nome_majorant (C := 60*C) (β := 1/2) measurableSet_Ioc
    ((axisIntegratedKernel_measurable n).mono_measure (Measure.restrict_mono hS le_rfl))
    (by norm_num) hD hI hImg ?_
  intro u hu
  have hA := (axisA_pos hu.1).1
  have hDn := (axisLegendreD_pos n hu.1).le
  have hW : axisLegendreD n u ≤ C*axisEll u^2*exp (-(axisEll u/2)) :=
    (axisLegendreD_le_W n u).trans (axisLegendreW_small_nome_bound n hu.1 hu.2)
  have hX := axisXi_small_nome_bound hu.1 hu.2
  rw [abs_mul,abs_of_pos hA] at hX
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hDn,abs_div,abs_of_pos hA,
    abs_of_nonpos (by norm_num : (-2:ℝ) ≤ 0),neg_neg]
  apply (mul_le_mul_iff_of_pos_left hA).1
  calc
    _ = (axisAOne u*|axisXi u|)*axisLegendreD n u := by ring
    _ ≤ (120*axisEll u^2)*(C*axisEll u^2*exp (-(axisEll u/2))) :=
      mul_le_mul_of_nonneg hX hW (by positivity) (by positivity)
    _ = _ := by
      rw [show -(1/2:ℝ)*axisEll u = -(axisEll u/2) by ring]
      field_simp [hA.ne']
      ring

private theorem axisIntegratedKernel_large (n : ℕ) :
    IntegrableOn (fun u => axisXi u*axisLegendreD n u) (Ioi axisUB) := by
  let S := Ioi axisUB
  have hS : S ⊆ Ioi 0 := Ioi_subset_Ioi axisUB_pos.le
  have hI := (axisTailT_strictMonoOn.mono hS).injOn
  have hD (u : ℝ) (hu : u ∈ S) : HasDerivWithinAt axisTailT (2/axisATwo u) S u :=
    (axisTailT_hasDerivAt (hS hu)).hasDerivWithinAt
  have hImg : axisTailT '' S ⊆ Ioi 0 := by
    rintro _ ⟨u,hu,rfl⟩
    exact mul_pos pi_pos (axisPeriod_pos (hS hu))
  refine integral_nome_majorant (C := 32000*π) (β := 1) measurableSet_Ioi
    ((axisIntegratedKernel_measurable n).mono_measure (Measure.restrict_mono hS le_rfl))
    (by norm_num) hD hI hImg ?_
  intro u hu
  have hA := (axisA_pos (hS hu)).2
  have hDn := (axisLegendreD_pos n (hS hu)).le
  have hW := (axisLegendreD_le_W n u).trans (axisLegendreW_large_nome_bound n (hS hu) hu.le)
  have hX := axisXi_large_nome_bound (hS hu) hu.le
  rw [abs_mul,abs_of_pos hA] at hX
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hDn,abs_of_pos (div_pos two_pos hA),neg_one_mul]
  apply (mul_le_mul_iff_of_pos_left hA).1
  calc
    _ = (axisATwo u*|axisXi u|)*axisLegendreD n u := by ring
    _ ≤ (500*axisTailT u^4)*(128*π*exp (-axisTailT u)) :=
      mul_le_mul_of_nonneg hX hW (by positivity) (by positivity)
    _ = _ := by field_simp [hA.ne']; ring

theorem axisIntegratedKernel_integrable (n : ℕ) :
    IntegrableOn (fun u => axisXi u*axisLegendreD n u) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi axisUB_pos.le]
  exact (axisIntegratedKernel_small n).union (axisIntegratedKernel_large n)

end

end PersymmetricExtremals.Chains.SineContinuum
