import PersymmetricExtremals.Chains.SineContinuum.ComplexEllipticCutValues
import PersymmetricExtremals.Chains.SineContinuum.SpatialContourLegendreBoundary
import PersymmetricExtremals.Chains.SineContinuum.AxisMode
import PersymmetricExtremals.Chains.SineContinuum.Article

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter Set
open scoped Topology ComplexConjugate

noncomputable section

/-- The elliptic parameter on the upper angular strip. -/
def spatialContourParameter (θ : ℂ) : ℂ := (1-Complex.cos θ)/2

/-- The sine profile with the two continuation banks appropriate to the upper
angular strip. The first elliptic argument is in the upper half-plane. -/
def spatialContourPhi (θ : ℂ) : ℂ :=
  Complex.sin θ * complexEllipticFUpper (spatialContourParameter θ) *
    complexEllipticF (1-spatialContourParameter θ)

private theorem spatialContourParameter_im (θ : ℂ) :
    (spatialContourParameter θ).im = Real.sin θ.re*Real.sinh θ.im/2 := by
  unfold spatialContourParameter
  rw [Complex.div_im]
  simp [spatialContour_cos_im,Complex.normSq,Complex.sub_im,
    Complex.one_im,Complex.sub_re]
  ring

private theorem spatialContourParameter_open_im {θ : ℂ}
    (hθ : θ∈Ioo (0:ℝ) Real.pi ×ℂ Ioi (0:ℝ)) : 0<(spatialContourParameter θ).im := by
  rw [spatialContourParameter_im]
  exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1.1 hθ.1.2)
    (Real.sinh_pos_iff.mpr hθ.2)) (by norm_num)

private theorem spatialContourParameter_closed_im {θ : ℂ}
    (hθ : θ∈Icc (0:ℝ) Real.pi ×ℂ Ici (0:ℝ)) : 0≤(spatialContourParameter θ).im := by
  rw [spatialContourParameter_im]
  exact div_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.1 hθ.1.2)
    (Real.sinh_nonneg_iff.mpr hθ.2)) (by norm_num)

private theorem spatialContourParameter_continuous : Continuous spatialContourParameter := by
  unfold spatialContourParameter
  fun_prop

private theorem spatialContourParameter_analytic (θ : ℂ) :
    AnalyticAt ℂ spatialContourParameter θ := by
  unfold spatialContourParameter
  fun_prop

theorem spatialContourPhi_analyticAt {θ : ℂ} (hθ : θ∈Ioo (0:ℝ) Real.pi ×ℂ Ioi (0:ℝ)) :
    AnalyticAt ℂ spatialContourPhi θ := by
  have hIm := spatialContourParameter_open_im hθ
  have hA : spatialContourParameter θ∈ellipticEulerDomain := Or.inr hIm.ne'
  have hB : 1-spatialContourParameter θ∈ellipticEulerDomain := Or.inr (by simpa using hIm.ne')
  have hAp := (complexEllipticF_analyticOnNhd _ hA).comp (spatialContourParameter_analytic θ)
  have hConst : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) θ := analyticAt_const
  have hCp : AnalyticAt ℂ (fun z => 1-spatialContourParameter z) θ :=
    hConst.sub (spatialContourParameter_analytic θ)
  have hBp : AnalyticAt ℂ (fun z => complexEllipticF (1-spatialContourParameter z)) θ :=
    (complexEllipticF_analyticOnNhd _ hB).comp_of_eq hCp rfl
  have hE : spatialContourPhi =ᶠ[𝓝 θ] fun z => Complex.sin z *
      complexEllipticF (spatialContourParameter z)*complexEllipticF (1-spatialContourParameter z) := by
    have hmem : ∀ᶠ p in 𝓝 (spatialContourParameter θ), p∈ellipticEulerDomain :=
      ellipticEulerDomain_isOpen.mem_nhds hA
    filter_upwards [spatialContourParameter_continuous.continuousAt.tendsto.eventually hmem] with z hz
    simp [spatialContourPhi,complexEllipticFUpper_eq hz]
  exact (((Complex.analyticAt_sin.mul hAp).mul hBp)).congr hE.symm

theorem spatialContourPhi_continuousOn :
    ContinuousOn spatialContourPhi spatialContourClosedStrip := by
  have hp (θ : ℂ) (hθ : θ∈spatialContourClosedStrip) :
      0≤(spatialContourParameter θ).im :=
    spatialContourParameter_closed_im ⟨hθ.1,hθ.2.1⟩
  have hpOne (θ : ℂ) (hθ : θ∈spatialContourClosedStrip) :
      spatialContourParameter θ≠1 := by
    intro he
    apply spatialContour_cos_ne_neg_one hθ
    unfold spatialContourParameter at he
    linear_combination -2*he
  have hpZero (θ : ℂ) (hθ : θ∈spatialContourClosedStrip) :
      spatialContourParameter θ≠0 := by
    intro he
    apply spatialContour_cos_ne_one hθ
    unfold spatialContourParameter at he
    linear_combination -2*he
  have hcA : ContinuousOn (fun θ => complexEllipticFUpper (spatialContourParameter θ))
      spatialContourClosedStrip := by
    apply complexEllipticFUpper_continuousOn_upperHalf.comp spatialContourParameter_continuous.continuousOn
    exact fun θ hθ => ⟨hp θ hθ,hpOne θ hθ⟩
  have hcB : ContinuousOn (fun θ => complexEllipticF (1-spatialContourParameter θ))
      spatialContourClosedStrip := by
    have hcP : Continuous (fun θ => 1-spatialContourParameter θ) :=
      continuous_const.sub spatialContourParameter_continuous
    apply complexEllipticF_continuousOn_lowerHalf.comp hcP.continuousOn
    refine fun θ hθ => ⟨?_,?_⟩
    · change (1-spatialContourParameter θ).im≤0
      simp only [sub_im,one_im,zero_sub,neg_nonpos]
      exact hp θ hθ
    · exact fun h => hpZero θ hθ (sub_eq_self.mp h)
  exact (Complex.continuous_sin.continuousOn.mul hcA).mul hcB

theorem spatialContourPhi_reflect (θ : ℂ) :
    spatialContourPhi ((Real.pi:ℂ)-conj θ)=conj (spatialContourPhi θ) := by
  have hp : spatialContourParameter ((Real.pi:ℂ)-conj θ)=1-conj (spatialContourParameter θ) := by
    unfold spatialContourParameter
    rw [Complex.cos_sub,Complex.cos_pi,Complex.sin_pi,zero_mul,add_zero,neg_one_mul]
    simp only [map_div₀,map_sub,map_one,map_ofNat,Complex.cos_conj]
    ring
  have hs : Complex.sin ((Real.pi:ℂ)-conj θ)=conj (Complex.sin θ) := by
    rw [Complex.sin_sub,Complex.sin_pi,Complex.cos_pi,zero_mul,neg_one_mul,zero_sub,neg_neg,
      Complex.sin_conj]
  rw [spatialContourPhi,hs,hp,sub_sub_cancel]
  simp only [spatialContourPhi,complexEllipticFUpper,map_mul,map_sub,map_one,conj_conj]
  ring

theorem spatialContourPhi_bottom {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) Real.pi) :
    spatialContourPhi (θ:ℂ)=(sineDensity (θ/Real.pi):ℂ) := by
  let p := (1-Real.cos θ)/2
  have hp : p∈Ioo (0:ℝ) 1 := by
    have hP : -1 < Real.cos θ ∧ Real.cos θ < 1 := ⟨
      (Real.strictAntiOn_cos ⟨hθ.1.le,hθ.2.le⟩ ⟨Real.pi_pos.le,le_rfl⟩ hθ.2).trans_eq'
        Real.cos_pi,
      (Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨hθ.1.le,hθ.2.le⟩ hθ.1).trans_eq
        Real.cos_zero⟩
    unfold p
    constructor <;> linarith [hP.1,hP.2]
  have hpC : spatialContourParameter (θ:ℂ)=(p:ℂ) := by
    unfold spatialContourParameter p
    push_cast
    rfl
  have hp₁ : 0≤1-p := sub_nonneg.mpr hp.2.le
  have hp₂ : 1-p<1 := sub_lt_self _ hp.1
  have hpar : sineParameter (θ/Real.pi)=p := by
    unfold sineParameter
    rw [mul_div_cancel₀ _ Real.pi_ne_zero]
    have h := Real.cos_two_mul (θ/2)
    rw [show 2*(θ/2)=θ by ring] at h
    unfold p
    nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
  have hθπ : Real.pi*(θ/Real.pi)=θ := by field_simp
  rw [spatialContourPhi,hpC,complexEllipticFUpper_eq (Or.inl hp.2),
    complexEllipticF_ofReal hp.1.le hp.2,show 1-(p:ℂ)=((1-p:ℝ):ℂ) by push_cast; rfl,
    complexEllipticF_ofReal hp₁ hp₂,sineDensity,hθπ,hpar]
  push_cast
  rfl

private theorem axisAmplitude_sq_eq {u : ℝ} (hu : 0<u) :
    axisAmplitude u^2=Real.sinh u*(1-axisLambda u) := by
  have hp := axisLambda_mem hu
  have hPower : (axisLambda u ^ (1/4:ℝ))^2=Real.sqrt (axisLambda u) := by
    rw [← Real.rpow_mul_natCast hp.1.le,Real.sqrt_eq_rpow,
      show (1/4:ℝ)*((2:ℕ):ℝ)=1/2 by norm_num]
  rw [axisAmplitude,mul_pow,Real.sq_sqrt (by norm_num),hPower,(axisLambda_hyperbolic hu).2.1]
  field_simp [(sub_pos.mpr hp.2).ne']

theorem spatialContourPhi_left {u : ℝ} (hu : 0<u) :
    spatialContourPhi ((u:ℂ)*I) =
      (axisAOne u:ℂ)+I*(axisPsiOne u*axisPsiTwo u:ℝ) := by
  let x := (1+Real.cosh u)/2
  let l := axisLambda u
  have hl := axisLambda_mem hu
  have hx : 1<x := by dsimp [x]; linarith [Real.one_lt_cosh.mpr hu.ne']
  have hc : Real.cosh u=(1+l)/(1-l) := (axisLambda_hyperbolic hu).2.2
  have hn : 1-l≠0 := (sub_pos.mpr (show l<1 from hl.2)).ne'
  have hX : x=1/(1-l) := by
    dsimp only [x]
    rw [hc]
    field_simp [hn]
    ring
  have hX' : x⁻¹=1-l := by rw [hX,one_div,inv_inv]
  have hp : spatialContourParameter ((u:ℂ)*I)=((1-x:ℝ):ℂ) := by
    unfold spatialContourParameter
    rw [spatialContour_cos_axis]
    dsimp only [x]
    push_cast
    ring
  rw [spatialContourPhi,hp,spatialContour_sin_axis,
    complexEllipticFUpper_eq (Or.inl (by simpa using sub_lt_self (1:ℝ) (zero_lt_one.trans hx))),
    complexEllipticF_negative_value hx,show 1-((1-x:ℝ):ℂ)=(x:ℂ) by push_cast; ring,
    complexEllipticF_lower_value hx,hX',sub_sub_cancel,axisAOne,axisPsiOne_formula,axisPsiTwo_formula]
  have hS : ((Real.sqrt (1-l):ℝ):ℂ)^2=((1-l:ℝ):ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hl.2.le)
  have hA : ((Real.sqrt 2 * l^(1/4:ℝ):ℝ):ℂ)^2=((Real.sinh u*(1-l):ℝ):ℂ) := by
    exact_mod_cast axisAmplitude_sq_eq hu
  push_cast at hS hA ⊢
  have hI := Complex.I_sq
  linear_combination (Complex.sinh (u:ℂ))*((hypergeometricF l:ℂ)^2+
    I*(hypergeometricF l:ℂ)*(hypergeometricF (1-l):ℂ))*hS -
    ((hypergeometricF l:ℂ)^2+I*(hypergeometricF l:ℂ)*(hypergeometricF (1-l):ℂ))*hA -
    (Complex.sinh (u:ℂ))*(Real.sqrt (1-l):ℂ)^2*(hypergeometricF l:ℂ)^2*hI

theorem spatialContourPhi_left_real_square {u : ℝ} (hu : 0<u) :
    (spatialContourPhi ((u:ℂ)*I)^2).re = -4*axisR u := by
  rw [spatialContourPhi_left hu,pow_two,Complex.mul_re]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,one_mul,zero_mul,mul_zero,
    sub_zero,zero_add,add_zero]
  unfold axisR axisAOne axisATwo
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
