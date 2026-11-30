import PersymmetricExtremals.Chains.SineContinuum.SpatialContourProductBounds

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter MeasureTheory
open scoped Interval Topology

noncomputable section

private theorem shifted_exp_polynomial_tendsto_zero :
    Tendsto (fun y : ℝ => (1+y)^4*Real.exp (-(1/2)*y)) atTop (𝓝 0) := by
  have hShift : Tendsto (fun y : ℝ => 1+y) atTop atTop := by
    simpa only [add_comm (1:ℝ),id_eq] using (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (1/2) (by norm_num)).comp hShift
  have h' := h.const_mul (Real.exp (1/2))
  simp only [mul_zero,Function.comp_apply] at h'
  refine h'.congr fun y => ?_
  rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  calc
    _ = (1+y)^4*(Real.exp (1/2)*Real.exp (-(1/2)*(1+y))) := by ring
    _ = _ := by rw [← Real.exp_add,show (1/2:ℝ)+(-(1/2)*(1+y))=-(1/2)*y by ring]

theorem spatialContourIntegrand_exp_tail (n : ℕ) :
    ∃ C>0, ∃ T≥(1:ℝ), ∀ θ∈spatialContourClosedStrip, T≤θ.im →
      ‖spatialContourIntegrand n θ‖≤C*Real.exp (-(1/2)*θ.im) := by
  obtain ⟨C,hC,hG⟩ := spatialContourIntegrand_top_bound n
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (shifted_exp_polynomial_tendsto_zero.eventually
      (Iic_mem_nhds (by norm_num : (0:ℝ)<1)))
  let T' := max T (max 1 (Real.log 32))
  refine ⟨C,hC,T', (le_max_left _ _).trans (le_max_right _ _),?_⟩
  intro θ hθ h
  have hA : 0≤θ.im := hθ.2.1
  have h32 : Real.log 32≤θ.im := ((le_max_right _ _).trans (le_max_right _ _)).trans h
  have hP : (1+θ.im)^4*Real.exp (-(1/2)*θ.im)≤1 := hT θ.im ((le_max_left _ _).trans h)
  have hE : Real.exp (-((2*(n:ℝ)+1)*θ.im))≤Real.exp (-θ.im) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show (0:ℝ)≤n by positivity) hA]
  calc
    _ ≤ C*(1+θ.im)^4*Real.exp (-((2*(n:ℝ)+1)*θ.im)) := hG θ hθ h32
    _ ≤ C*(1+θ.im)^4*Real.exp (-θ.im) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = C*((1+θ.im)^4*Real.exp (-(1/2)*θ.im))*Real.exp (-(1/2)*θ.im) := by
      rw [show -θ.im=(-(1/2)*θ.im)+(-(1/2)*θ.im) by ring,Real.exp_add]
      ring
    _ ≤ _ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hC.le) (Real.exp_pos _).le

private theorem spatialContour_line_mem {x t : ℝ} (hx : x∈Icc (0:ℝ) Real.pi) (ht : 0≤t) :
    (x:ℂ)+(t:ℂ)*I∈Icc (0:ℝ) Real.pi ×ℂ Ici (0:ℝ) := by
  simpa [Complex.mem_reProdIm,mul_re,mul_im] using And.intro hx ht

private theorem spatialContour_line_mem_exceptCorners {x t : ℝ}
    (hx : x∈Icc (0:ℝ) Real.pi) (ht : 0<t) :
    (x:ℂ)+(t:ℂ)*I∈spatialContourClosedStrip := by
  have h := spatialContour_line_mem hx ht.le
  refine ⟨h.1,h.2,?_,?_⟩
  · intro h₀
    have := congrArg Complex.im h₀
    simp [mul_im] at this
    exact ht.ne' this
  · intro h₁
    have := congrArg Complex.im h₁
    simp [mul_im] at this
    exact ht.ne' this

theorem spatialContourIntegrand_side_integrable (n : ℕ) {x : ℝ}
    (hx : x∈Icc (0:ℝ) Real.pi) :
    IntegrableOn (fun t : ℝ => spatialContourIntegrand n ((x:ℂ)+(t:ℂ)*I)) (Ioi 0) := by
  obtain ⟨C,hC,T,hT,hB⟩ := spatialContourIntegrand_exp_tail n
  have hT₀ : 0≤T := zero_le_one.trans hT
  let z (t : ℝ) : ℂ := (x:ℂ)+(t:ℂ)*I
  let f (t : ℝ) := spatialContourIntegrand n (z t)
  have hz : Continuous z := by unfold z; fun_prop
  have hc : ContinuousOn f (Ici 0) :=
    (spatialContourIntegrand_continuousOn n).comp hz.continuousOn
      (fun _ ht => spatialContour_line_mem hx ht)
  have hCompact : IntegrableOn f (Ioc 0 T) :=
    ((hc.mono (fun _ ht => ht.1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hExp : IntegrableOn (fun t : ℝ => C*Real.exp (-(1/2)*t)) (Ioi T) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-(1/2):ℝ)<0) T).const_mul C
  have hLarge : IntegrableOn f (Ioi T) := by
    refine hExp.mono' ((hc.mono (fun _ ht => hT₀.trans ht.le)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=T))] with t ht
    have ht₀ : 0<t := hT₀.trans_lt ht
    have hzI : (z t).im=t := by simp [z,mul_im]
    have hb := hB (z t) (spatialContour_line_mem_exceptCorners hx ht₀)
      (by rw [hzI]; exact ht.le)
    simpa only [hzI] using hb
  have hu : Ioc 0 T ∪ Ioi T = Ioi 0 := Ioc_union_Ioi_eq_Ioi hT₀
  rw [← hu]
  exact hCompact.union hLarge

theorem spatialContourIntegrand_top_tendsto (n : ℕ) :
    Tendsto (fun T : ℝ => ∫ x in (0:ℝ)..Real.pi,
      spatialContourIntegrand n ((x:ℂ)+(T:ℂ)*I)) atTop (𝓝 0) := by
  obtain ⟨C,hC,T,hT,hB⟩ := spatialContourIntegrand_exp_tail n
  have hE : Tendsto (fun t : ℝ => C*Real.exp (-(1/2)*t)) atTop (𝓝 0) := by
    have hN : Tendsto (fun t : ℝ => -(1/2)*t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa only [mul_zero,Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp hN).const_mul C
  refine halfStrip_top_integral_tendsto_zero Real.pi_pos.le hE ?_
  filter_upwards [eventually_ge_atTop T] with t ht x hx
  have ht₀ : 0<t := zero_lt_one.trans_le (hT.trans ht)
  have hzI : ((x:ℂ)+(t:ℂ)*I).im=t := by simp [mul_im]
  have hb := hB _ (spatialContour_line_mem_exceptCorners hx ht₀) (by rwa [hzI])
  simpa only [hzI] using hb

theorem spatialContourIntegrand_boundary (n : ℕ) :
    (∫ x in (0:ℝ)..Real.pi, spatialContourIntegrand n (x:ℂ)) +
      I*(∫ t in Ioi (0:ℝ), spatialContourIntegrand n ((Real.pi:ℂ)+(t:ℂ)*I)) -
      I*(∫ t in Ioi (0:ℝ), spatialContourIntegrand n ((t:ℂ)*I))=0 := by
  apply integral_boundary_halfStrip Real.pi_pos (spatialContourIntegrand_continuousOn n)
    (fun _ h => (spatialContourIntegrand_analyticAt n h).differentiableAt.differentiableWithinAt)
  · simpa only [Complex.ofReal_zero,zero_add] using spatialContourIntegrand_side_integrable n
      (show (0:ℝ)∈Icc (0:ℝ) Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
  · exact spatialContourIntegrand_side_integrable n
      (show Real.pi∈Icc (0:ℝ) Real.pi from ⟨Real.pi_pos.le,le_rfl⟩)
  · exact spatialContourIntegrand_top_tendsto n

end
end PersymmetricExtremals.Chains.SineContinuum
