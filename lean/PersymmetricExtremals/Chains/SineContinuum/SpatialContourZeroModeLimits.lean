import PersymmetricExtremals.Chains.SineContinuum.SpatialContourZeroModes
import PersymmetricExtremals.Chains.SineContinuum.AxisModeUniqueness
import PersymmetricExtremals.Chains.SineContinuum.LegendreFormModes

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter
open scoped Topology

noncomputable section

private theorem sqrt_ofReal_nonneg {x : ℝ} (hx : 0≤x) :
    Complex.sqrt (x:ℂ)=(Real.sqrt x:ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,add_self_div_two]

/-- The bottom limits of the two continued modes, in the normalization of §6.1. -/
theorem spatialContourZeroModes_real {t : ℝ} (ht : t∈Ioo (0:ℝ) Real.pi) :
    spatialContourZeroModeOne (t:ℂ)=
      (Real.sqrt (Real.sin t)*LegendreForm.leftMode t:ℝ) ∧
    spatialContourZeroModeTwo (t:ℂ)=
      (Real.sqrt (Real.sin t)*LegendreForm.rightMode t:ℝ) := by
  let p := LegendreForm.angularParameter t
  have hp := LegendreForm.angularParameter_mem_open ht
  have hs := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le
  have hP : spatialContourParameter (t:ℂ)=(p:ℂ) := by
    dsimp only [spatialContourParameter,p]
    rw [LegendreForm.angularParameter_eq_cos]
    push_cast
    rfl
  have hPc : 1-(p:ℂ)=((1-p:ℝ):ℂ) := by push_cast; rfl
  have hS : Complex.sqrt (Complex.sin (t:ℂ))=(Real.sqrt (Real.sin t):ℂ) := by
    rw [← Complex.ofReal_sin,sqrt_ofReal_nonneg hs]
  constructor
  · rw [spatialContourZeroModeOne,hP,hS,complexEllipticFUpper_eq (Or.inl hp.2),
      complexEllipticF_ofReal hp.1.le hp.2,Complex.ofReal_mul]
    rfl
  · rw [spatialContourZeroModeTwo,hP,hS,hPc,complexEllipticF_ofReal (sub_nonneg.mpr hp.2.le)
      (sub_lt_self 1 hp.1)]
    change _=((Real.sqrt (Real.sin t)*hypergeometricF (LegendreForm.angularParameter (Real.pi-t)):ℝ):ℂ)
    rw [LegendreForm.angularParameter_reflect,Complex.ofReal_mul]

theorem spatialContourZeroModes_left_parameter (u : ℝ) :
    spatialContourParameter ((u:ℂ)*I) = -(Real.sinh (u/2)^2:ℝ) := by
  unfold spatialContourParameter
  rw [spatialContour_cos_axis]
  have hC := Real.cosh_two_mul (u/2)
  rw [show (2:ℝ)*(u/2)=u by ring] at hC
  have h : (1-Real.cosh u)/2=-(Real.sinh (u/2)^2) := by
    linarith only [hC,Real.cosh_sq_sub_sinh_sq (u/2)]
  exact_mod_cast h

private theorem ofReal_hasDerivAt {f : ℝ → ℝ} {d u : ℝ} (h : HasDerivAt f d u) :
    HasDerivAt (fun x => (f x:ℂ)) (d:ℂ) u :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u h

/-- The two continued functions solve the zero-mode equation on the imaginary axis. -/
theorem spatialContourZeroModes_axis_equation {u : ℝ} (hu : 0<u) :
    let A (x : ℝ) := spatialContourZeroModeOne ((x:ℂ)*I)
    let B (x : ℝ) := spatialContourZeroModeTwo ((x:ℂ)*I)
    HasDerivAt (deriv A) ((axisPotential u:ℂ)*A u) u ∧
    HasDerivAt (deriv B) ((axisPotential u:ℂ)*B u) u := by
  intro A B
  let e := Complex.exp ((Real.pi/4:ℝ)*I)
  have hE₁ {x : ℝ} (hx : 0<x) : A =ᶠ[𝓝 x] (fun y => e*(axisPsiOne y:ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (spatialContourZeroModes_axis hy).1
  have hE₂ {x : ℝ} (hx : 0<x) : B =ᶠ[𝓝 x]
      (fun y => e*((axisPsiTwo y:ℂ)-I*(axisPsiOne y:ℂ))) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (spatialContourZeroModes_axis hy).2
  have hD₁ {x : ℝ} (hx : 0<x) : deriv A x=e*((deriv axisPsiOne x:ℝ):ℂ) := by
    have h := (ofReal_hasDerivAt (axisPsiOne_secondOrder x hx).1.hasDerivAt).const_mul e
    exact (h.congr_of_eventuallyEq (hE₁ hx)).deriv
  have hD₂ {x : ℝ} (hx : 0<x) :
      deriv B x=e*(((deriv axisPsiTwo x:ℝ):ℂ)-I*((deriv axisPsiOne x:ℝ):ℂ)) := by
    have h := ((ofReal_hasDerivAt (axisPsiTwo_secondOrder x hx).1.hasDerivAt).sub
      ((ofReal_hasDerivAt (axisPsiOne_secondOrder x hx).1.hasDerivAt).const_mul I)).const_mul e
    exact (h.congr_of_eventuallyEq (hE₂ hx)).deriv
  have hD₁' : deriv A =ᶠ[𝓝 u] (fun y => e*((deriv axisPsiOne y:ℝ):ℂ)) :=
    (show ∀ᶠ y in 𝓝 u, y∈Ioi (0:ℝ) from Ioi_mem_nhds hu).mono fun _ hy => hD₁ hy
  have hD₂' : deriv B =ᶠ[𝓝 u]
      (fun y => e*(((deriv axisPsiTwo y:ℝ):ℂ)-I*((deriv axisPsiOne y:ℝ):ℂ))) :=
    (show ∀ᶠ y in 𝓝 u, y∈Ioi (0:ℝ) from Ioi_mem_nhds hu).mono fun _ hy => hD₂ hy
  constructor
  · apply (((ofReal_hasDerivAt (axisPsiOne_secondOrder u hu).2).const_mul e).congr_of_eventuallyEq hD₁').congr_deriv
    rw [show A u=e*(axisPsiOne u:ℂ) from (spatialContourZeroModes_axis hu).1]
    push_cast
    ring
  · have h := ((ofReal_hasDerivAt (axisPsiTwo_secondOrder u hu).2).sub
      ((ofReal_hasDerivAt (axisPsiOne_secondOrder u hu).2).const_mul I)).const_mul e
    apply (h.congr_of_eventuallyEq hD₂').congr_deriv
    rw [show B u=e*((axisPsiTwo u:ℂ)-I*(axisPsiOne u:ℂ)) from (spatialContourZeroModes_axis hu).2]
    push_cast
    ring

/-- The regular and logarithmic coefficients at the lower left corner. -/
theorem spatialContourZeroModes_corner_limits :
    let e := Complex.exp ((Real.pi/4:ℝ)*I)
    Tendsto (fun u : ℝ => spatialContourZeroModeOne ((u:ℂ)*I)/(Real.sqrt u:ℂ))
      (𝓝[>] 0) (𝓝 e) ∧
    Tendsto (fun u : ℝ => spatialContourZeroModeTwo ((u:ℂ)*I)/(Real.sqrt u:ℂ)-
      e*((((1/Real.pi)*Real.log (64/u^2):ℝ):ℂ)-I)) (𝓝[>] 0) (𝓝 0) := by
  intro e
  have h1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp axisPsiOne_normalized_tendsto).const_mul e
  have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp axisPsiTwo_normalized_error_tendsto
  have h1' := Complex.continuous_ofReal.continuousAt.tendsto.comp axisPsiOne_normalized_tendsto
  constructor
  · have hT := h1.congr' (show (fun u : ℝ => e*((axisPsiOne u/Real.sqrt u:ℝ):ℂ)) =ᶠ[𝓝[>] 0]
        (fun u => spatialContourZeroModeOne ((u:ℂ)*I)/(Real.sqrt u:ℂ)) by
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [show spatialContourZeroModeOne ((u:ℂ)*I)=e*(axisPsiOne u:ℂ)
        from (spatialContourZeroModes_axis hu).1]
      push_cast
      ring)
    simpa only [Complex.ofReal_one,mul_one] using hT
  · have h := (h2.sub ((h1'.sub (tendsto_const_nhds (x := (1:ℂ)))).const_mul I)).const_mul e
    simp only [Complex.ofReal_zero,Complex.ofReal_one,sub_self,mul_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [show spatialContourZeroModeTwo ((u:ℂ)*I)=e*((axisPsiTwo u:ℂ)-I*(axisPsiOne u:ℂ))
      from (spatialContourZeroModes_axis hu).2]
    dsimp only [Function.comp_apply]
    push_cast
    ring

end
end PersymmetricExtremals.Chains.SineContinuum
