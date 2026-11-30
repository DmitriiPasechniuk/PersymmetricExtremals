import PersymmetricExtremals.Chains.SineContinuum.SpatialContourPhi
import PersymmetricExtremals.Chains.SineContinuum.AxisModeWronskian
import Mathlib.Analysis.Complex.SqrtDeriv

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter
open scoped Topology

noncomputable section

def spatialContourZeroModeOne (θ : ℂ) : ℂ :=
  Complex.sqrt (Complex.sin θ)*complexEllipticFUpper (spatialContourParameter θ)

def spatialContourZeroModeTwo (θ : ℂ) : ℂ :=
  Complex.sqrt (Complex.sin θ)*complexEllipticF (1-spatialContourParameter θ)

private theorem spatialContourPhase_sqrt_sinh {u : ℝ} (hu : 0<u) :
    Complex.sqrt ((Real.sinh u:ℂ)*I) =
      Complex.exp ((Real.pi/4:ℝ)*I)*(Real.sqrt (Real.sinh u):ℂ) := by
  have hs : 0<Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hn : ‖(Real.sinh u:ℂ)*I‖=Real.sinh u := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  have he : Real.sqrt (Real.sinh u/2)=Real.sqrt 2/2*Real.sqrt (Real.sinh u) := by
    have h₁ : 0≤Real.sqrt (Real.sinh u/2) := Real.sqrt_nonneg _
    have h₂ : 0≤Real.sqrt 2/2*Real.sqrt (Real.sinh u) := by positivity
    apply (sq_eq_sq₀ h₁ h₂).1
    rw [Real.sq_sqrt (by positivity),mul_pow,div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt hs.le]
    ring
  rw [Complex.sqrt_eq_real_add_ite,hn,Complex.exp_ofReal_mul_I,Real.cos_pi_div_four,Real.sin_pi_div_four]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,sub_zero,mul_one,
    ite_eq_left hs.le,one_mul,add_zero,he]
  push_cast
  ring

private theorem spatialContourZeroMode_scale {u : ℝ} (hu : 0<u) :
    Real.sqrt (Real.sinh u)*Real.sqrt (1-axisLambda u)=axisAmplitude u := by
  have hL := axisLambda_mem hu
  have hS := Real.sinh_pos_iff.mpr hu
  have hP : 0≤axisLambda u := hL.1.le
  have hA : 0≤axisAmplitude u := by unfold axisAmplitude; positivity
  apply (sq_eq_sq₀ (by positivity) hA).1
  rw [mul_pow,Real.sq_sqrt hS.le,Real.sq_sqrt (sub_nonneg.mpr hL.2.le),
    axisModeAmplitude_sq_hyperbolic hu]

/-- The exact left-edge values of the two continued solutions. -/
theorem spatialContourZeroModes_axis {u : ℝ} (hu : 0<u) :
    let ζ := Complex.exp ((Real.pi/4:ℝ)*I)
    spatialContourZeroModeOne ((u:ℂ)*I)=ζ*(axisPsiOne u:ℂ) ∧
    spatialContourZeroModeTwo ((u:ℂ)*I)=ζ*((axisPsiTwo u:ℂ)-I*(axisPsiOne u:ℂ)) := by
  intro ζ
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
  have hs : Complex.sqrt (Complex.sin ((u:ℂ)*I))=ζ*(Real.sqrt (Real.sinh u):ℂ) := by
    rw [spatialContour_sin_axis]
    exact spatialContourPhase_sqrt_sinh hu
  have hprod : (Real.sqrt (Real.sinh u):ℂ)*(Real.sqrt (1-l):ℂ)=(axisAmplitude u:ℂ) := by
    exact_mod_cast spatialContourZeroMode_scale hu
  have hu1 : complexEllipticFUpper ((1-x:ℝ):ℂ)=complexEllipticF ((1-x:ℝ):ℂ) :=
    complexEllipticFUpper_eq (Or.inl (by simpa using sub_lt_self (1:ℝ) (zero_lt_one.trans hx)))
  constructor
  · rw [spatialContourZeroModeOne,hp,hs,hu1,complexEllipticF_negative_value hx,hX',sub_sub_cancel]
    change _=ζ*((axisAmplitude u*hypergeometricF l:ℝ):ℂ)
    push_cast
    rw [← hprod]
    ring
  · rw [spatialContourZeroModeTwo,hp,hs,show 1-((1-x:ℝ):ℂ)=(x:ℂ) by push_cast; ring,
      complexEllipticF_lower_value hx,hX',sub_sub_cancel]
    change _=ζ*(((axisAmplitude u*hypergeometricF (1-l):ℝ):ℂ)-
      I*((axisAmplitude u*hypergeometricF l:ℝ):ℂ))
    push_cast
    rw [← hprod]
    ring

private theorem spatialContourZeroModes_parameter_im (θ : ℂ) :
    (spatialContourParameter θ).im=Real.sin θ.re*Real.sinh θ.im/2 := by
  unfold spatialContourParameter
  rw [Complex.div_im]
  simp [spatialContour_cos_im,Complex.normSq,Complex.sub_im,Complex.one_im,Complex.sub_re]
  ring

private theorem spatialContourZeroModes_sin_re (θ : ℂ) :
    (Complex.sin θ).re=Real.sin θ.re*Real.cosh θ.im := by
  conv_lhs =>
    rw [← Complex.re_add_im θ,Complex.sin_add,Complex.cos_mul_I,Complex.sin_mul_I,
      ← Complex.ofReal_cos,← Complex.ofReal_cosh,← Complex.ofReal_sin,← Complex.ofReal_sinh]
  simp [Complex.mul_re,Complex.mul_im,Complex.sin_ofReal_re]

/-- Each mode is holomorphic in the open upper angular strip. -/
theorem spatialContourZeroModes_analytic :
    let S := Ioo (0:ℝ) Real.pi ×ℂ Ioi (0:ℝ)
    AnalyticOnNhd ℂ spatialContourZeroModeOne S ∧ AnalyticOnNhd ℂ spatialContourZeroModeTwo S := by
  intro S
  have hpA (θ : ℂ) : AnalyticAt ℂ spatialContourParameter θ := by
    unfold spatialContourParameter
    fun_prop
  have hpC : Continuous spatialContourParameter := by unfold spatialContourParameter; fun_prop
  have hIm {θ : ℂ} (hθ : θ∈S) : 0<(spatialContourParameter θ).im := by
    rw [spatialContourZeroModes_parameter_im]
    exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1.1 hθ.1.2)
      (Real.sinh_pos_iff.mpr hθ.2)) (by norm_num)
  have hopen : IsOpen S := isOpen_Ioo.reProdIm isOpen_Ioi
  have hS {θ : ℂ} (hθ : θ∈S) : DifferentiableAt ℂ (fun z : ℂ => Complex.sqrt (Complex.sin z)) θ := by
    apply (Complex.differentiableAt_sqrt ?_).comp θ Complex.differentiable_sin.differentiableAt
    apply Or.inl
    rw [spatialContourZeroModes_sin_re]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1.1 hθ.1.2) (Real.cosh_pos _)
  constructor
  · apply DifferentiableOn.analyticOnNhd _ hopen
    intro θ hθ
    have hA : spatialContourParameter θ∈ellipticEulerDomain := Or.inr (hIm hθ).ne'
    have hF := (complexEllipticF_analyticOnNhd _ hA).comp (hpA θ)
    have hE : (fun z => complexEllipticFUpper (spatialContourParameter z)) =ᶠ[𝓝 θ]
        (fun z => complexEllipticF (spatialContourParameter z)) := by
      filter_upwards [hpC.continuousAt.tendsto.eventually (ellipticEulerDomain_isOpen.mem_nhds hA)] with z hz
      exact complexEllipticFUpper_eq hz
    exact ((hS hθ).mul (hF.congr hE.symm).differentiableAt).differentiableWithinAt
  · apply DifferentiableOn.analyticOnNhd _ hopen
    intro θ hθ
    have hB : 1-spatialContourParameter θ∈ellipticEulerDomain := Or.inr (by simpa using (hIm hθ).ne')
    have hConst : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) θ := analyticAt_const
    have hF := (complexEllipticF_analyticOnNhd _ hB).comp_of_eq (hConst.sub (hpA θ)) rfl
    exact ((hS hθ).mul hF.differentiableAt).differentiableWithinAt

theorem spatialContourZeroModes_continuousOn :
    ContinuousOn spatialContourZeroModeOne spatialContourClosedStrip ∧
    ContinuousOn spatialContourZeroModeTwo spatialContourClosedStrip := by
  have hS : ContinuousOn (fun z : ℂ => Complex.sqrt (Complex.sin z)) spatialContourClosedStrip := by
    intro θ hθ
    apply ((Complex.continuousAt_sqrt (Or.inl ?_)).comp Complex.continuous_sin.continuousAt).continuousWithinAt
    rw [spatialContourZeroModes_sin_re]
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.1 hθ.1.2) (Real.cosh_pos _).le
  have hp : Continuous spatialContourParameter := by unfold spatialContourParameter; fun_prop
  have hIm {θ : ℂ} (hθ : θ∈spatialContourClosedStrip) : 0≤(spatialContourParameter θ).im := by
    rw [spatialContourZeroModes_parameter_im]
    exact div_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.1 hθ.1.2)
      (Real.sinh_nonneg_iff.mpr hθ.2.1)) (by norm_num)
  have hOne {θ : ℂ} (hθ : θ∈spatialContourClosedStrip) : spatialContourParameter θ≠1 := by
    intro he
    apply spatialContour_cos_ne_neg_one hθ
    unfold spatialContourParameter at he
    linear_combination -2*he
  have hZero {θ : ℂ} (hθ : θ∈spatialContourClosedStrip) : spatialContourParameter θ≠0 := by
    intro he
    apply spatialContour_cos_ne_one hθ
    unfold spatialContourParameter at he
    linear_combination -2*he
  have hA : ContinuousOn (fun z => complexEllipticFUpper (spatialContourParameter z))
      spatialContourClosedStrip :=
    complexEllipticFUpper_continuousOn_upperHalf.comp hp.continuousOn
      (fun _ hz => ⟨hIm hz,hOne hz⟩)
  have hB : ContinuousOn (fun z => complexEllipticF (1-spatialContourParameter z))
      spatialContourClosedStrip := by
    apply complexEllipticF_continuousOn_lowerHalf.comp (continuous_const.sub hp).continuousOn
    refine fun z hz => ⟨?_,fun h => hZero hz (sub_eq_self.mp h)⟩
    change (1-spatialContourParameter z).im≤0
    simpa only [Complex.sub_im,Complex.one_im,zero_sub,neg_nonpos] using hIm hz
  exact ⟨hS.mul hA,hS.mul hB⟩

end
end PersymmetricExtremals.Chains.SineContinuum
