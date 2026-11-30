import PersymmetricExtremals.Chains.SineContinuum.AxisKernelTailBounds

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The integral estimate with the nome bounds and the support of the negative part furnished
by the separate estimates of §6.3 and Appendix B.5. -/
theorem axisKernelTail_of_bounds {b : ℝ}
    (hb : 0 < b) (hT : 229/100 ≤ axisTailT b)
    (hsmall : ∀ u : ℝ, 0 < u → u ≤ b → 0 ≤ deriv axisR u)
    (hnome : ∀ {r : ℝ}, 0 < r → r < 51/500 → r^2 < 1/96 →
      (1-2*r^2)^2 ≤ nomePi r ∧ 19/20 ≤ nomePi r ∧
      (0 ≤ nomePiOne r ∧ nomePiOne r ≤ 32*r^2))
    (hσ : ∀ {r : ℝ}, 0 ≤ r → r < 1 → sigma₁ r ≤ (1-r^2)⁻¹) :
    IntegrableOn axisKernelTailIntegrand (Ioi 0) ∧
    IntegrableOn axisKernelTailEnvelope (Ioi (axisTailT b)) ∧
    axisKernelTail = (∫ u in Ioi b, axisKernelTailIntegrand u) ∧
    axisKernelTail ≤ (∫ t in Ioi (axisTailT b), axisKernelTailEnvelope t) ∧
    (∫ t in Ioi (axisTailT b), axisKernelTailEnvelope t) ≤
      900*(∫ t in Ioi (2:ℝ), t^3*exp (-7*t)) ∧
    900*(∫ t in Ioi (2:ℝ), t^3*exp (-7*t)) ≤ (14400/11)*exp (-14) ∧
    (14400/11)*exp (-14) < (1/500:ℝ) := by
  let S := Ioi b
  let T := Ioi (axisTailT b)
  let H := fun t : ℝ => 900*(t^3*exp (-7*t))
  have hST : S ⊆ Ioi 0 := Ioi_subset_Ioi hb.le
  have hJI : InjOn axisTailT S := (axisTailT_strictMonoOn.mono hST).injOn
  have hJ (u : ℝ) (hu : u ∈ S) : HasDerivWithinAt axisTailT (2/axisATwo u) S u :=
    (axisTailT_hasDerivAt (hST hu)).hasDerivWithinAt
  have hImg : axisTailT '' S ⊆ T := by
    rintro _ ⟨u,hu,rfl⟩
    exact axisTailT_strictMonoOn hb (hST hu) hu
  have hT₂ : T ⊆ Ioi (2:ℝ) := Ioi_subset_Ioi ((by norm_num : (2:ℝ) ≤ 229/100).trans hT)
  have hG (t : ℝ) (ht : t ∈ T) :
      0 ≤ axisKernelTailEnvelope t ∧ axisKernelTailEnvelope t ≤ H t := by
    have ht' := hT.trans ht.le
    have hE := axisTail_nome_range ht'
    obtain ⟨p₀,p₁,p₂,p₃⟩ := hnome (exp_pos (-t)) hE.1 hE.2
    exact axisKernelTailEnvelope_bounds ht' p₀ p₁ p₂ p₃
      (hσ (exp_pos (-t)).le (hE.1.trans (by norm_num)))
  have hH₂ : IntegrableOn H (Ioi 2) := axisTail_kernel_majorant_integral.1.const_mul _
  have hH := hH₂.mono_set hT₂
  have hGa : 0 ≤ᵐ[volume.restrict T] axisKernelTailEnvelope :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => (hG t ht).1)
  have hGi : IntegrableOn axisKernelTailEnvelope T :=
    hH.mono_nonneg axisKernelTailEnvelope_measurable.aestronglyMeasurable hGa
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => (hG t ht).2))
  have hJac (u : ℝ) (hu : u ∈ S) : |2/axisATwo u| = 2/axisATwo u :=
    abs_of_nonneg (div_nonneg (by norm_num) (axisA_pos (hST hu)).2.le)
  let M := fun u : ℝ => (2/axisATwo u) * axisKernelTailEnvelope (axisTailT u)
  have hMeq : EqOn (fun u : ℝ => |2/axisATwo u| • axisKernelTailEnvelope (axisTailT u)) M S := by
    intro u hu
    simp only [smul_eq_mul, hJac u hu, M]
  have hMi : IntegrableOn M S :=
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hJ hJI
      axisKernelTailEnvelope).mp (hGi.mono_set hImg)).congr_fun hMeq measurableSet_Ioi
  have hMaj (u : ℝ) (hu : u ∈ S) : axisKernelTailIntegrand u ≤ M u := by
    have htu : axisTailT u ∈ T := hImg ⟨u,hu,rfl⟩
    have hE := axisTail_nome_range (hT.trans htu.le)
    have hr : 0 < axisComplementNome u := exp_pos _
    have h := axisTail_nome_eq u
    rw [h] at hE
    exact axisKernelTailIntegrand_le (hST hu) (hnome hr hE.1 hE.2).2.2.1
  have hIa : 0 ≤ᵐ[volume.restrict S] axisKernelTailIntegrand :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => axisKernelTailIntegrand_nonneg (hST hu))
  have hI : IntegrableOn axisKernelTailIntegrand S :=
    hMi.mono_nonneg
      (axisKernelTailIntegrand_measurable.mono_measure (Measure.restrict_mono hST le_rfl)) hIa
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hMaj))
  have hInd : EqOn (S.indicator axisKernelTailIntegrand) axisKernelTailIntegrand (Ioi 0) := by
    intro u hu
    by_cases hus : b < u
    · exact indicator_of_mem (show u ∈ S from hus) _
    · rw [indicator_of_notMem (show u ∉ S from hus) _,
        axisKernelTailIntegrand_zero (hsmall u hu (le_of_not_gt hus))]
  have hEq : axisKernelTail = (∫ u in S, axisKernelTailIntegrand u) := by
    unfold axisKernelTail
    rw [← setIntegral_congr_fun measurableSet_Ioi hInd, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr hST]
  have hMbound : (∫ u in S, M u) ≤ (∫ t in T, axisKernelTailEnvelope t) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hMeq,
      ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hJ hJI]
    exact setIntegral_mono_set hGi hGa (ae_of_all _ hImg)
  have hHa : 0 ≤ᵐ[volume.restrict (Ioi (2:ℝ))] H :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t (ht : 2 < t) => by
      have ht' : 0 ≤ t := zero_le_two.trans ht.le
      dsimp [H]
      positivity)
  refine ⟨(hI.integrable_indicator measurableSet_Ioi).integrableOn.congr_fun hInd measurableSet_Ioi,
    hGi, hEq, ?_, ?_, axisTail_kernel_majorant_integral.2⟩
  · rw [hEq]
    exact (setIntegral_mono_on hI hMi measurableSet_Ioi hMaj).trans hMbound
  · calc
      _ ≤ (∫ t in T, H t) := setIntegral_mono_on hGi hH measurableSet_Ioi (fun t ht => (hG t ht).2)
      _ ≤ (∫ t in Ioi (2:ℝ), H t) := setIntegral_mono_set hH₂ hHa (ae_of_all _ hT₂)
      _ = _ := integral_const_mul _ _

end

end PersymmetricExtremals.Chains.SineContinuum
