import PersymmetricExtremals.Chains.SineContinuum.AxisLegendrePairingBounds
import PersymmetricExtremals.Chains.SineContinuum.AxisKernelShiftedIntegrated

/-! Absolute convergence and vanishing boundaries for the real Appell pairing. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

private theorem axisTailT_tendsto_atTop : Tendsto axisTailT atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let B := max b 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hP : 0 < π^2/B := div_pos (pow_pos pi_pos 2) hB
  have hsmall : ∀ᶠ u in atTop, axisEll u < π^2/B :=
    axisEll_endpoints.2.eventually (Iio_mem_nhds hP)
  filter_upwards [eventually_gt_atTop (0:ℝ),hsmall] with u hu hEll
  have he : axisTailT u = π^2/axisEll u := by
    rw [axisTailT,(axisNome_period_relations hu).1]
    ring
  rw [he]
  apply (le_max_left b 1).trans
  apply (le_div_iff₀ (axisEll_pos hu)).2
  simpa only [mul_comm] using ((lt_div_iff₀ hB).1 hEll).le

private theorem nome_exp_majorant_integrable {β C : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ => (C/2)*(t^4*exp (-β*t))) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((4:ℕ):ℝ)) (p := 1)
    (by norm_num) (by norm_num) hβ
  exact (show IntegrableOn (fun t : ℝ => t^4*exp (-β*t)) (Ioi 0) from by
    simpa only [rpow_natCast,rpow_one] using hi).const_mul _

private theorem integrableOn_from_nome_bound {S : Set ℝ} {f φ J A : ℝ → ℝ} {C β : ℝ}
    (hS : MeasurableSet S) (hm : AEStronglyMeasurable f (volume.restrict S))
    (hβ : 0 < β) (hφ : ∀ u ∈ S, HasDerivWithinAt φ (J u) S u) (hInj : InjOn φ S)
    (hImg : φ '' S ⊆ Ioi 0) (hA : ∀ u ∈ S, 0 < A u)
    (hJ : ∀ u ∈ S, |J u| = 2/A u)
    (hBd : ∀ u ∈ S, |A u*f u| ≤ C*φ u^4*exp (-β*φ u)) : IntegrableOn f S := by
  let g (t : ℝ) := (C/2)*(t^4*exp (-β*t))
  have hi : IntegrableOn (fun u => |J u| • g (φ u)) S :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul hS hφ hInj g).1
      ((nome_exp_majorant_integrable (C := C) hβ).mono_set hImg)
  apply hi.mono' hm
  apply (ae_restrict_iff' hS).2
  refine ae_of_all _ fun u hu => ?_
  rw [Real.norm_eq_abs,smul_eq_mul,hJ u hu]
  apply (mul_le_mul_iff_of_pos_left (hA u hu)).1
  obtain h := hBd u hu
  rw [abs_mul,abs_of_pos (hA u hu)] at h
  refine h.trans_eq ?_
  dsimp [g]
  field_simp [(hA u hu).ne']

private theorem integrableOn_from_two_nomes {f : ℝ → ℝ} {C D : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi (0:ℝ))))
    (hSmall : ∀ u > 0, u ≤ axisUB → |axisAOne u*f u| ≤ C*axisEll u^4*exp (-(axisEll u/2)))
    (hLarge : ∀ u > 0, axisUB ≤ u → |axisATwo u*f u| ≤ D*axisTailT u^4*exp (-axisTailT u)) :
    IntegrableOn f (Ioi 0) := by
  let S := Ioc (0:ℝ) axisUB
  let T := Ioi axisUB
  have hS : S ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hT : T ⊆ Ioi 0 := Ioi_subset_Ioi axisUB_pos.le
  have hI₁ : IntegrableOn f S := by
    refine integrableOn_from_nome_bound (C := C) (β := 1/2) (A := axisAOne) measurableSet_Ioc
      (hf.mono_measure (Measure.restrict_mono hS le_rfl)) (by norm_num)
      (fun u hu => (axisEll_hasDerivAt (hS hu)).hasDerivWithinAt)
      (axisEll_strictAntiOn.mono hS).injOn ?_ (fun _ hu => (axisA_pos (hS hu)).1) ?_ ?_
    · rintro _ ⟨u,hu,rfl⟩
      exact axisEll_pos (hS hu)
    · intro u hu
      rw [abs_div,abs_neg,abs_of_pos two_pos,abs_of_pos (axisA_pos (hS hu)).1]
    · intro u hu
      rw [show -(1/2:ℝ)*axisEll u = -(axisEll u/2) by ring]
      exact hSmall u hu.1 hu.2
  have hI₂ : IntegrableOn f T := by
    refine integrableOn_from_nome_bound (C := D) (β := 1) (A := axisATwo) measurableSet_Ioi
      (hf.mono_measure (Measure.restrict_mono hT le_rfl)) (by norm_num)
      (fun u hu => (axisTailT_hasDerivAt (hT hu)).hasDerivWithinAt)
      (axisTailT_strictMonoOn.mono hT).injOn ?_ (fun _ hu => (axisA_pos (hT hu)).2) ?_ ?_
    · rintro _ ⟨u,hu,rfl⟩
      exact mul_pos pi_pos (axisPeriod_pos (hT hu))
    · intro u hu
      exact abs_of_pos (div_pos two_pos (axisA_pos (hT hu)).2)
    · intro u hu
      simpa only [neg_one_mul] using hLarge u (hT hu) hu.le
  rw [← Ioc_union_Ioi_eq_Ioi axisUB_pos.le]
  exact hI₁.union hI₂

private theorem axisLegendre_appell_integrability (n : ℕ) :
    IntegrableOn (fun u => axisR u*deriv (axisLegendreW n) u) (Ioi 0) ∧
    IntegrableOn (fun u => deriv axisR u*axisLegendreW n u) (Ioi 0) ∧
    IntegrableOn (fun u => axisXiZero u*axisLegendreW n u) (Ioi 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hR : ContinuousOn axisR (Ioi 0) :=
    fun u hu => (axisR_differentiable₃ u hu).1.continuousAt.continuousWithinAt
  have hRm : AEMeasurable axisR μ := hR.aemeasurable measurableSet_Ioi
  have hW : AEMeasurable (axisLegendreW n) μ := by
    have hc : ContinuousOn (axisLegendreW n) (Ioi 0) :=
      fun u hu => (axisLegendreW_differentiable₃ n u hu).1.continuousAt.continuousWithinAt
    exact hc.aemeasurable measurableSet_Ioi
  have hV : AEMeasurable (axisThirdOrder axisR) μ := by
    unfold axisThirdOrder
    exact (((measurable_deriv _).aemeasurable).add
      (((measurable_deriv axisR).div (continuous_sinh.pow 2).measurable).aemeasurable)).sub
      ((continuous_cosh.measurable.aemeasurable.mul hRm).div (continuous_sinh.pow 3).measurable.aemeasurable)
  obtain ⟨C,_,hSmall⟩ := axisLegendrePairing_q_majorant n
  obtain ⟨D,_,hLarge⟩ := axisLegendrePairing_rho_majorant n
  exact ⟨integrableOn_from_two_nomes (hRm.mul (measurable_deriv _).aemeasurable).aestronglyMeasurable
      (fun u hu hb => (hSmall u hu hb).2.2.1) (fun u hu hb => (hLarge u hu hb).2.2.1),
    integrableOn_from_two_nomes ((measurable_deriv _).aemeasurable.mul hW).aestronglyMeasurable
      (fun u hu hb => (hSmall u hu hb).2.2.2.1) (fun u hu hb => (hLarge u hu hb).2.2.2.1),
    integrableOn_from_two_nomes (hV.neg.mul hW).aestronglyMeasurable
      (fun u hu hb => (hSmall u hu hb).2.2.2.2) (fun u hu hb => (hLarge u hu hb).2.2.2.2)⟩

private theorem nome_majorant_tendsto {β C : ℝ} (hβ : 0 < β) :
    Tendsto (fun t : ℝ => C*t^4*exp (-β*t)) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4:ℕ):ℝ) β hβ
  have h' : Tendsto (fun t : ℝ => t^4*exp (-β*t)) atTop (𝓝 0) := by
    simpa only [rpow_natCast] using h
  have h'' := (tendsto_const_nhds (x := C)).mul h'
  simpa only [Pi.mul_apply,mul_zero,mul_assoc] using h''

private theorem axisLegendre_boundary_zero {f : ℝ → ℝ} {C D : ℝ}
    (hSmall : ∀ u > 0, u ≤ axisUB → |f u| ≤ C*axisEll u^4*exp (-(axisEll u/2)))
    (hLarge : ∀ u > 0, axisUB ≤ u → |f u| ≤ D*axisTailT u^4*exp (-axisTailT u)) :
    Tendsto f (𝓝[>]0) (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  have hS := (nome_majorant_tendsto (C := C) (show (0:ℝ) < 1/2 by norm_num)).comp axisEll_endpoints.1
  have hT := (nome_majorant_tendsto (C := D) (show (0:ℝ) < 1 by norm_num)).comp axisTailT_tendsto_atTop
  constructor
  · apply squeeze_zero_norm' ?_ (by simpa only [Function.comp_def,show ∀ x : ℝ, -(1/2:ℝ)*x=-(x/2) from fun _ => by ring] using hS)
    filter_upwards [Ioo_mem_nhdsGT axisUB_pos] with u hu
    rw [Real.norm_eq_abs]
    exact hSmall u hu.1 hu.2.le
  · apply squeeze_zero_norm' ?_ (by simpa only [Function.comp_def,neg_one_mul] using hT)
    filter_upwards [eventually_ge_atTop axisUB] with u hu
    rw [Real.norm_eq_abs]
    exact hLarge u (axisUB_pos.trans_le hu) hu

theorem axisLegendre_appell_boundaries (n : ℕ) :
    (Tendsto (fun u => axisR u*axisLegendreW n u) (𝓝[>]0) (𝓝 0) ∧
      Tendsto (fun u => axisR u*axisLegendreW n u) atTop (𝓝 0)) ∧
    (Tendsto (axisAppellBoundary axisR (axisLegendreW n)) (𝓝[>]0) (𝓝 0) ∧
      Tendsto (axisAppellBoundary axisR (axisLegendreW n)) atTop (𝓝 0)) := by
  obtain ⟨C,_,hSmall⟩ := axisLegendrePairing_q_majorant n
  obtain ⟨D,_,hLarge⟩ := axisLegendrePairing_rho_majorant n
  exact ⟨axisLegendre_boundary_zero (fun u hu hb => (hSmall u hu hb).1)
      (fun u hu hb => (hLarge u hu hb).1),
    axisLegendre_boundary_zero (fun u hu hb => (hSmall u hu hb).2.1) (fun u hu hb => (hLarge u hu hb).2.1)⟩

theorem axisLegendre_real_pairing (n : ℕ) :
    let ν := (n:ℝ)+1/2
    IntegrableOn (fun u => axisR u*deriv (axisLegendreW n) u) (Ioi 0) ∧
    IntegrableOn (fun u => deriv axisR u*axisLegendreW n u) (Ioi 0) ∧
    IntegrableOn (fun u => axisXiZero u*axisLegendreW n u) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), axisR u*deriv (axisLegendreW n) u) =
      -(∫ u in Ioi (0:ℝ), deriv axisR u*axisLegendreW n u) ∧
    (∫ u in Ioi (0:ℝ), axisR u*axisThirdOrder (axisLegendreW n) u) =
      4*ν^2*(∫ u in Ioi (0:ℝ), axisR u*deriv (axisLegendreW n) u) ∧
    (∫ u in Ioi (0:ℝ), axisR u*axisThirdOrder (axisLegendreW n) u) =
      ∫ u in Ioi (0:ℝ), axisXiZero u*axisLegendreW n u := by
  obtain ⟨h₁,h₂,h₃⟩ := axisLegendre_appell_integrability n
  obtain ⟨⟨hR₀,hRTop⟩,⟨hB₀,hBTop⟩⟩ := axisLegendre_appell_boundaries n
  exact ⟨h₁,h₂,h₃,axisLegendre_pairing_of_endpoint_bounds n h₁ h₂ h₃ hR₀ hRTop hB₀ hBTop⟩

end

end PersymmetricExtremals.Chains.SineContinuum
