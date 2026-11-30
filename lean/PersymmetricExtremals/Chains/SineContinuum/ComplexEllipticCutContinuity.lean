import PersymmetricExtremals.Chains.SineContinuum.ComplexEllipticCutKernels

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex MeasureTheory Set Filter
open scoped Interval Topology

noncomputable section

private theorem cutRadicand_continuousWithinAt {a : ℂ} (ha : a∈ellipticLowerHalf)
    (g : ℂ → ℝ) (hg : ContinuousAt g a) (hg₀ : 0≤g a)
    (hpos : ∀ᶠ z in 𝓝[ellipticLowerHalf] a, 0≤g z)
    (hne : 1-a*(g a:ℂ) ≠ 0) :
    ContinuousWithinAt (fun z => (Complex.sqrt (1-z*(g z:ℂ)))⁻¹) ellipticLowerHalf a := by
  let G (z : ℂ) := 1-z*(g z:ℂ)
  have hG : ContinuousAt G a :=
    continuousAt_const.sub (continuousAt_id.mul (continuous_ofReal.continuousAt.comp hg))
  have hIm (z : ℂ) (hz : z∈ellipticLowerHalf) (hp : 0≤g z) : 0≤(G z).im := by
    simp only [G,sub_im,one_im,mul_im,ofReal_im,ofReal_re,mul_zero,zero_add,zero_sub]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hz hp)
  have hmem : G ⁻¹' {w : ℂ | 0≤w.im} ∈ 𝓝[ellipticLowerHalf] a := by
    filter_upwards [self_mem_nhdsWithin, hpos] with z hz hp
    exact hIm z hz hp
  have hC0 : ContinuousWithinAt Complex.sqrt {w : ℂ | 0≤w.im} (G a) :=
    ellipticSqrt_continuousOn_closedUpper (G a) (hIm a ha hg₀)
  have hC : ContinuousWithinAt (fun z => Complex.sqrt (G z)) ellipticLowerHalf a :=
    hC0.comp_of_preimage_mem_nhdsWithin hG.continuousWithinAt hmem
  have hS : Complex.sqrt (G a) ≠ 0 := by
    intro h0
    have hn := ellipticSqrt_norm (G a)
    rw [h0,norm_zero] at hn
    have hN : ‖G a‖=0 := by
      rw [← Real.sq_sqrt (norm_nonneg _),← hn]
      norm_num
    exact hne (norm_eq_zero.mp hN)
  exact hC.inv₀ hS

private theorem ellipticCut_beta_continuousWithinAt {a : ℂ} (ha : a∈ellipticLowerHalf)
    (g : ℂ → ℝ) (hg : ContinuousAt g a) (hg₀ : g a∈Ioo (0:ℝ) 1)
    (hne : 1-a*(g a:ℂ) ≠ 0) :
    ContinuousWithinAt (fun z => complexEllipticBetaKernel z (g z)) ellipticLowerHalf a := by
  have hs : ContinuousAt (fun z => ((Real.sqrt (g z*(1-g z)):ℝ):ℂ)) a :=
    continuous_ofReal.continuousAt.comp
      (Real.continuous_sqrt.continuousAt.comp (hg.mul (continuousAt_const.sub hg)))
  have hS : ((Real.sqrt (g a*(1-g a)):ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (mul_pos hg₀.1 (sub_pos.mpr hg₀.2))).ne'
  have hpos : ∀ᶠ z in 𝓝[ellipticLowerHalf] a, 0≤g z := by
    have hp : ∀ᶠ z in 𝓝 a, 0<g z := hg.tendsto.eventually (Ioi_mem_nhds hg₀.1)
    exact (hp.filter_mono nhdsWithin_le_nhds).mono (fun _ h => h.le)
  exact (hs.inv₀ hS).continuousWithinAt.mul
    (cutRadicand_continuousWithinAt ha g hg hg₀.1.le hpos hne)

private theorem cutLeft_continuousWithinAt {a : ℂ} (ha : a∈ellipticLowerHalf)
    (haR : 1<a.re) {u : ℝ} (hu : u∈Ioo 0 1) :
    ContinuousWithinAt (fun z => ellipticCutLeftKernel z u) ellipticLowerHalf a := by
  have ha0 : 0<a.re := zero_lt_one.trans haR
  have hr := continuous_re.continuousAt.inv₀ ha0.ne'
  have h₀ : 0<a.re⁻¹ := inv_pos.mpr ha0
  have h₁ : a.re⁻¹<1 := (inv_lt_one₀ ha0).mpr haR
  let g (z : ℂ) := z.re⁻¹*u
  have hg : ContinuousAt g a := hr.mul continuousAt_const
  have hg₀ : g a∈Ioo (0:ℝ) 1 := ⟨mul_pos h₀ hu.1,
    (mul_le_of_le_one_right h₀.le hu.2.le).trans_lt h₁⟩
  have he : (1-a*(g a:ℂ)).re=1-u := by
    simp only [sub_re,one_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,g]
    rw [← mul_assoc, mul_inv_cancel₀ ha0.ne',one_mul]
  have hne : 1-a*(g a:ℂ) ≠ 0 := fun h =>
    (sub_pos.mpr hu.2).ne' (by rw [← he,h,zero_re])
  exact hr.continuousWithinAt.smul (ellipticCut_beta_continuousWithinAt ha g hg hg₀ hne)

private theorem cutRight_continuousWithinAt {a : ℂ} (ha : a∈ellipticLowerHalf)
    (haR : 1<a.re) {u : ℝ} (hu : u∈Ioo 0 1) :
    ContinuousWithinAt (fun z => ellipticCutRightKernel z u) ellipticLowerHalf a := by
  have ha0 : 0<a.re := zero_lt_one.trans haR
  have hr := continuous_re.continuousAt.inv₀ ha0.ne'
  have h₀ : 0<a.re⁻¹ := inv_pos.mpr ha0
  have h₁ : a.re⁻¹<1 := (inv_lt_one₀ ha0).mpr haR
  let g (z : ℂ) := 1-(1-z.re⁻¹)*u
  have hg : ContinuousAt g a :=
    continuousAt_const.sub ((continuousAt_const.sub hr).mul continuousAt_const)
  have hgu := mul_le_of_le_one_right (sub_nonneg.mpr h₁.le) hu.2.le
  have hg₀ : g a∈Ioo (0:ℝ) 1 := ⟨by dsimp [g]; linarith,
    sub_lt_self _ (mul_pos (sub_pos.mpr h₁) hu.1)⟩
  have he : (1-a*(g a:ℂ)).re=(1-a.re)*(1-u) := by
    simp only [sub_re,one_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,g]
    linear_combination -u * (mul_inv_cancel₀ ha0.ne')
  have hne : 1-a*(g a:ℂ) ≠ 0 := fun h =>
    (mul_ne_zero (sub_ne_zero.mpr haR.ne) (sub_pos.mpr hu.2).ne')
      (by rw [← he,h,zero_re])
  exact (continuousAt_const.sub hr).continuousWithinAt.smul
    (ellipticCut_beta_continuousWithinAt ha g hg hg₀ hne)

private theorem cutKernels_integrable {z : ℂ} (hz : 1<z.re) :
    IntegrableOn (ellipticCutLeftKernel z) (Ioo (0:ℝ) 1) ∧
    IntegrableOn (ellipticCutRightKernel z) (Ioo (0:ℝ) 1) := by
  obtain ⟨hB,_⟩ := profileAbel_arcsine_normalization (show (1:ℝ)∈Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)
  let c := z.re⁻¹*(1-z.re⁻¹)
  have hL : Integrable (fun u => (Real.sqrt c)⁻¹*(Real.sqrt (u*(1-u)))⁻¹)
      (volume.restrict (Ioo (0:ℝ) 1)) := hB.const_mul _
  have hR : Integrable (fun u => (Real.sqrt (c*(z.re-1)))⁻¹*(Real.sqrt (u*(1-u)))⁻¹)
      (volume.restrict (Ioo (0:ℝ) 1)) := hB.const_mul _
  refine ⟨hL.mono' ((ellipticCutLeftKernel_measurable z).aestronglyMeasurable) ?_,
    hR.mono' ((ellipticCutRightKernel_measurable z).aestronglyMeasurable) ?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=1))] with u hu
    exact (ellipticCut_kernels_norm_bound hz le_rfl le_rfl hu).1
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=1))] with u hu
    exact (ellipticCut_kernels_norm_bound hz le_rfl le_rfl hu).2

/-- The Euler integral split at (t=1/\Re z). The split is valid even on
the cut, where each rescaled kernel has only integrable endpoint singularities. -/
theorem complexEllipticF_cut_split {z : ℂ} (hz : 1<z.re) :
    complexEllipticF z = (Real.pi:ℂ)⁻¹ *
      ((∫ u in Ioo (0:ℝ) 1, ellipticCutLeftKernel z u) +
        ∫ u in Ioo (0:ℝ) 1, ellipticCutRightKernel z u) := by
  let r := z.re⁻¹
  have hp : 0<z.re := zero_lt_one.trans hz
  have h₀ : 0<r := inv_pos.mpr hp
  have h₁ : r<1 := (inv_lt_one₀ hp).mpr hz
  have hS : 0<1-r := sub_pos.mpr h₁
  obtain ⟨hL,hR⟩ := cutKernels_integrable hz
  have hLi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hL
  have hRi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hR
  have hL' : IntervalIntegrable (complexEllipticBetaKernel z) volume 0 r := by
    change IntervalIntegrable (fun u => r • complexEllipticBetaKernel z (r*u)) volume 0 1 at hLi
    have hI : IntervalIntegrable (fun u => complexEllipticBetaKernel z (r*u)) volume 0 1 := by
      convert hLi.smul (r⁻¹) using 1
      funext u
      change _ = r⁻¹ • (r • complexEllipticBetaKernel z (r*u))
      rw [smul_smul,inv_mul_cancel₀ h₀.ne',one_smul]
    have hA := hI.comp_mul_left (c := r⁻¹)
    have hE (t : ℝ) : r*(r⁻¹*t)=t := by rw [← mul_assoc,mul_inv_cancel₀ h₀.ne',one_mul]
    simpa only [zero_div,one_div,inv_inv,hE] using hA
  have hR' : IntervalIntegrable (complexEllipticBetaKernel z) volume r 1 := by
    change IntervalIntegrable (fun u => (1-r) • complexEllipticBetaKernel z (1-(1-r)*u)) volume 0 1 at hRi
    have hI : IntervalIntegrable (fun u => complexEllipticBetaKernel z (1-(1-r)*u)) volume 0 1 := by
      convert hRi.smul ((1-r)⁻¹) using 1
      funext u
      change _ = (1-r)⁻¹ • ((1-r) • complexEllipticBetaKernel z (1-(1-r)*u))
      rw [smul_smul,inv_mul_cancel₀ hS.ne',one_smul]
    have hA := hI.comp_mul_left (c := (1-r)⁻¹)
    have hE (t : ℝ) : (1-r)*((1-r)⁻¹*t)=t := by
      rw [← mul_assoc,mul_inv_cancel₀ hS.ne',one_mul]
    have hB : IntervalIntegrable (fun u => complexEllipticBetaKernel z (1-u)) volume 0 (1-r) := by
      simpa only [zero_div,one_div,inv_inv,hE] using hA
    simpa only [sub_sub_cancel,sub_zero] using (hB.comp_sub_left (1:ℝ)).symm
  have eL : (∫ u in Ioo (0:ℝ) 1, ellipticCutLeftKernel z u)=
      ∫ t in (0:ℝ)..r, complexEllipticBetaKernel z t := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
    change (∫ u in (0:ℝ)..1, r • complexEllipticBetaKernel z (r*u))=_
    rw [intervalIntegral.integral_smul,intervalIntegral.smul_integral_comp_mul_left,mul_zero,mul_one]
  have eR : (∫ u in Ioo (0:ℝ) 1, ellipticCutRightKernel z u)=
      ∫ t in r..(1:ℝ), complexEllipticBetaKernel z t := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
    change (∫ u in (0:ℝ)..1, (1-r) • complexEllipticBetaKernel z (1-(1-r)*u))=_
    rw [intervalIntegral.integral_smul,
      intervalIntegral.smul_integral_comp_mul_left (f := fun t => complexEllipticBetaKernel z (1-t)),
      mul_zero,mul_one,intervalIntegral.integral_comp_sub_left,sub_zero]
    congr 1
    ring
  rw [complexEllipticF_beta,eL,eR,intervalIntegral.integral_add_adjacent_intervals hL' hR',
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

theorem complexEllipticF_continuousWithinAt_lowerCut {a : ℂ}
    (ha : a∈ellipticLowerHalf) (haR : 1<a.re) :
    ContinuousWithinAt complexEllipticF ellipticLowerHalf a := by
  let A := (1+a.re)/2
  let B := a.re+1
  let c := B⁻¹*(1-A⁻¹)
  have hA : 1<A := by dsimp [A]; linarith
  have hc : ∀ᶠ z in 𝓝[ellipticLowerHalf] a, A<z.re ∧ z.re<B := by
    have haR' : a.re∈Ioo A B := by dsimp [A,B]; constructor <;> linarith
    have h : ∀ᶠ z in 𝓝 a, A<z.re ∧ z.re<B :=
      continuous_re.continuousAt.tendsto.eventually (Ioo_mem_nhds haR'.1 haR'.2)
    exact h.filter_mono nhdsWithin_le_nhds
  obtain ⟨hBeta,_⟩ := profileAbel_arcsine_normalization
    (show (1:ℝ)∈Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have hl : Tendsto (fun z => ∫ u, ellipticCutLeftKernel z u ∂μ)
      (𝓝[ellipticLowerHalf] a) (𝓝 (∫ u, ellipticCutLeftKernel a u ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => (Real.sqrt c)⁻¹*(Real.sqrt (u*(1-u)))⁻¹)
      (Eventually.of_forall fun z => (ellipticCutLeftKernel_measurable z).aestronglyMeasurable)
      ?_ (hBeta.const_mul _) ?_
    · filter_upwards [hc] with z hz
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=1))] with u hu
      exact (ellipticCut_kernels_norm_bound hA hz.1.le hz.2.le hu).1
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=1))] with u hu
      exact cutLeft_continuousWithinAt ha haR hu
  have hr : Tendsto (fun z => ∫ u, ellipticCutRightKernel z u ∂μ)
      (𝓝[ellipticLowerHalf] a) (𝓝 (∫ u, ellipticCutRightKernel a u ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => (Real.sqrt (c*(A-1)))⁻¹*(Real.sqrt (u*(1-u)))⁻¹)
      (Eventually.of_forall fun z => (ellipticCutRightKernel_measurable z).aestronglyMeasurable)
      ?_ (hBeta.const_mul _) ?_
    · filter_upwards [hc] with z hz
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=1))] with u hu
      exact (ellipticCut_kernels_norm_bound hA hz.1.le hz.2.le hu).2
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=1))] with u hu
      exact cutRight_continuousWithinAt ha haR hu
  change Tendsto complexEllipticF (𝓝[ellipticLowerHalf] a) (𝓝 (complexEllipticF a))
  rw [complexEllipticF_cut_split haR]
  refine ((hl.add hr).const_mul _).congr' ?_
  filter_upwards [hc] with z hz
  exact (complexEllipticF_cut_split (hA.trans hz.1)).symm

end
end PersymmetricExtremals.Chains.SineContinuum
