import PersymmetricExtremals.Chains.SineContinuum.SpatialContourLegendre
import PersymmetricExtremals.Chains.SineContinuum.SpatialFerrersRealSide

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter Polynomial
open scoped Topology
noncomputable section

private theorem bottom_mem {t : ℝ} (ht : t∈Ioo (0:ℝ) Real.pi) :
    (t:ℂ)∈spatialContourClosedStrip := by
  refine ⟨by simpa using Ioo_subset_Icc_self ht,by simp,?_,?_⟩
  · exact_mod_cast ht.1.ne'
  · exact_mod_cast ht.2.ne

theorem spatialContourQ_bottom (n : ℕ) {t : ℝ} (ht : t∈Ioo (0:ℝ) Real.pi) :
    spatialContourQ n (t:ℂ) = (ferrersLegendreQ n (Real.cos t):ℂ) +
      (Real.pi/2:ℝ)*I*(legendre n (Real.cos t):ℂ) := by
  let x := Real.cos t
  have hx : x∈Ioo (-1:ℝ) 1 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    constructor <;> nlinarith only [Real.sin_sq_add_cos_sq t,sq_pos_of_pos hs]
  have hx₀ : 0<1+x := by linarith only [hx.1]
  have hx₁ : 0<1-x := by linarith only [hx.2]
  have hRat : spatialContourNeumannRatio (t:ℂ) = -(((1+x)/(1-x):ℝ):ℂ) := by
    unfold spatialContourNeumannRatio
    rw [← Complex.ofReal_cos]
    change ((x:ℂ)+1)/((x:ℂ)-1) = -(((1+x)/(1-x):ℝ):ℂ)
    push_cast
    rw [show (x:ℂ)-1=-(1-(x:ℂ)) by ring,div_neg,add_comm (x:ℂ) 1]
  have hLog : spatialContourNeumannLog (t:ℂ) = (Real.log ((1+x)/(1-x)):ℂ)+(Real.pi:ℂ)*I := by
    rw [spatialContourNeumannLog_eq_log (bottom_mem ht),hRat]
    have h := div_pos hx₀ hx₁
    rw [show -(((1+x)/(1-x):ℝ):ℂ) = (((-((1+x)/(1-x)):ℝ)):ℂ) by push_cast; rfl,
      Complex.log,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (neg_neg_of_pos h),neg_neg,
      Complex.arg_ofReal_of_neg (neg_neg_of_pos h)]
  rw [spatialContourQ,hLog,← Complex.ofReal_cos,complexLegendre_ofReal,legendreLogRemainder_ofReal,
    ferrersLegendreQ]
  change (1/2:ℂ)*(legendre n x:ℂ)*((Real.log ((1+x)/(1-x)):ℂ)+(Real.pi:ℂ)*I) -
    (((legendreLogRemainder n).eval x:ℝ):ℂ) =
    (((1/2)*legendre n x*Real.log ((1+x)/(1-x))-(legendreLogRemainder n).eval x:ℝ):ℂ)+
      (Real.pi/2:ℝ)*I*(legendre n x:ℂ)
  push_cast
  ring

theorem spatialContourZ_bottom_im (n : ℕ) {t : ℝ} (ht : t∈Ioo (0:ℝ) Real.pi) :
    (spatialContourZ n (t:ℂ)).im =
      Real.pi*(ferrersFirstAngle n t*ferrersSecondAngle n t) := by
  have hS : 0≤Real.sin t := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le
  rw [spatialContourZ,spatialContourQ_bottom n ht,← Complex.ofReal_sin]
  change _ = Real.pi*((Real.sqrt (Real.sin t)*legendre n (Real.cos t))*
    (Real.sqrt (Real.sin t)*ferrersLegendreQ n (Real.cos t)))
  simp only [pow_two,Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  linear_combination (-Real.pi*legendre n (Real.cos t)*ferrersLegendreQ n (Real.cos t))*
    (Real.mul_self_sqrt hS)

theorem spatialContourZDerivative_bottom_im (n : ℕ) {t : ℝ} (ht : t∈Ioo (0:ℝ) Real.pi) :
    (spatialContourZDerivative n (t:ℂ)).im=Real.pi*spatialFerrersPairDerivative n t := by
  have hc := ((spatialContourZ_analyticOnNhd n _ (bottom_mem ht)).differentiableAt.hasDerivAt).comp_ofReal
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
  have he : (fun u : ℝ => (spatialContourZ n (u:ℂ)).im) =ᶠ[𝓝 t]
      (fun u => Real.pi*(ferrersFirstAngle n u*ferrersSecondAngle n u)) :=
    (show ∀ᶠ u in 𝓝 t, u∈Ioo 0 Real.pi from Ioo_mem_nhds ht.1 ht.2).mono
      fun _ hu => spatialContourZ_bottom_im n hu
  have hP : HasDerivAt (fun u => ferrersFirstAngle n u*ferrersSecondAngle n u)
      (spatialFerrersPairDerivative n t) t := (ferrersAngle_pair_hasDerivAt n ht).differentiableAt.hasDerivAt
  exact (him.deriv.symm.trans he.deriv_eq).trans (hP.const_mul Real.pi).deriv

private theorem axis_mem {u : ℝ} (hu : 0<u) (a : ℝ) (ha : a∈Icc (0:ℝ) Real.pi) :
    ((a:ℂ)+(u:ℂ)*I)∈spatialContourClosedStrip := by
  have reEq : ((a:ℂ)+(u:ℂ)*I).re=a := by simp [Complex.mul_re]
  have imEq : ((a:ℂ)+(u:ℂ)*I).im=u := by simp [Complex.mul_im]
  refine ⟨by rw [reEq]; exact ha,by rw [imEq]; exact hu.le,?_,?_⟩
  · intro h
    have hm := congrArg Complex.im h
    rw [imEq,Complex.zero_im] at hm
    exact hu.ne' hm
  · intro h
    have hm := congrArg Complex.im h
    rw [imEq,Complex.ofReal_im] at hm
    exact hu.ne' hm

private theorem cosh_mem_cut {u : ℝ} (hu : 0<u) :
    ((Real.cosh u):ℂ)∈legendreCutDomain := by
  rintro ⟨t,ht,he⟩
  have hx := congrArg Complex.re he
  simp only [Complex.ofReal_re] at hx
  exact (Real.one_lt_cosh.mpr hu.ne').not_ge (hx ▸ ht.2)

private theorem neg_cosh_mem_cut {u : ℝ} (hu : 0<u) :
    -((Real.cosh u):ℂ)∈legendreCutDomain := by
  rintro ⟨t,ht,he⟩
  have hx := congrArg Complex.re he
  simp only [Complex.neg_re,Complex.ofReal_re] at hx
  have hp := Real.one_lt_cosh.mpr hu.ne'
  linarith only [ht.1,hx,hp]

theorem spatialContourZ_left (n : ℕ) {u : ℝ} (hu : 0<u) :
    spatialContourZ n ((u:ℂ)*I)=I*(axisLegendreW n u:ℂ) := by
  have hs : (u:ℂ)*I∈spatialContourClosedStrip := by
    simpa only [Complex.ofReal_zero,zero_add] using axis_mem hu 0 ⟨le_rfl,Real.pi_pos.le⟩
  rw [spatialContourZ_eq_neumann n hs (by rw [spatialContour_cos_axis]; exact cosh_mem_cut hu),
    spatialContour_sin_axis,spatialContour_cos_axis,complexLegendreQ_ofReal,
    axisLegendreW_formula n hu]
  push_cast
  ring

theorem spatialContourZ_right (n : ℕ) {u : ℝ} (hu : 0<u) :
    spatialContourZ n ((Real.pi:ℂ)+(u:ℂ)*I)=-I*(axisLegendreW n u:ℂ) := by
  have hs := axis_mem hu Real.pi ⟨Real.pi_pos.le,le_rfl⟩
  have hc : Complex.cos ((Real.pi:ℂ)+(u:ℂ)*I)=-((Real.cosh u):ℂ) := by
    rw [add_comm,Complex.cos_add_pi,spatialContour_cos_axis]
  have hn : Complex.sin ((Real.pi:ℂ)+(u:ℂ)*I)=-((Real.sinh u:ℂ)*I) := by
    rw [add_comm,Complex.sin_add_pi,spatialContour_sin_axis]
  rw [spatialContourZ_eq_neumann n hs (by rw [hc]; exact neg_cosh_mem_cut hu),hn,hc,
    complexLegendreQ_reflection,complexLegendreQ_ofReal,mul_pow,← pow_mul,
    show (n+1)*2=2*(n+1) by omega,pow_mul,show (-1:ℂ)^2=1 by norm_num,one_pow,one_mul,
    axisLegendreW_formula n hu]
  push_cast
  ring

private theorem axisLegendreW_differentiableAt (n : ℕ) {u : ℝ} (hu : 0<u) :
    DifferentiableAt ℝ (axisLegendreW n) u := by
  have hq : DifferentiableAt ℝ (realLegendreQ n) (Real.cosh u) :=
    (realLegendreQ_hasDerivAt n (Real.one_lt_cosh.mpr hu.ne')).differentiableAt
  have hh : DifferentiableAt ℝ (fun v => Real.sinh v*realLegendreQ n (Real.cosh v)^2) u :=
    Real.differentiable_sinh.differentiableAt.mul
      ((hq.comp u Real.differentiable_cosh.differentiableAt).pow 2)
  apply hh.congr_of_eventuallyEq
  exact (show ∀ᶠ v in 𝓝 u, 0<v from Ioi_mem_nhds hu).mono
    (fun _ hv => axisLegendreW_formula n hv)

private theorem axis_restrict_hasDerivAt (n : ℕ) {u : ℝ} (hu : 0<u)
    (a : ℝ) (ha : a∈Icc (0:ℝ) Real.pi) :
    HasDerivAt (fun v : ℝ => spatialContourZ n ((a:ℂ)+(v:ℂ)*I))
      (spatialContourZDerivative n ((a:ℂ)+(u:ℂ)*I)*I) u := by
  have hc : HasDerivAt (fun z : ℂ => (a:ℂ)+z*I) I (u:ℂ) := by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id (u:ℂ)).mul_const I).const_add (a:ℂ))
  exact (((spatialContourZ_analyticOnNhd n _ (axis_mem hu a ha)).differentiableAt.hasDerivAt).comp
    (u:ℂ) hc).comp_ofReal

theorem spatialContourZDerivative_left (n : ℕ) {u : ℝ} (hu : 0<u) :
    spatialContourZDerivative n ((u:ℂ)*I)=((deriv (axisLegendreW n) u:ℝ):ℂ) := by
  have ha := axis_restrict_hasDerivAt n hu 0 ⟨le_rfl,Real.pi_pos.le⟩
  simp only [Complex.ofReal_zero,zero_add] at ha
  have he : (fun v : ℝ => spatialContourZ n ((v:ℂ)*I)) =ᶠ[𝓝 u]
      (fun v => (axisLegendreW n v:ℂ)*I) :=
    (show ∀ᶠ v in 𝓝 u, 0<v from Ioi_mem_nhds hu).mono
      (fun _ hv => (spatialContourZ_left n hv).trans (mul_comm _ _))
  have hw := (axisLegendreW_differentiableAt n hu).hasDerivAt.ofReal_comp.mul_const I
  exact mul_right_cancel₀ Complex.I_ne_zero ((ha.deriv.symm.trans he.deriv_eq).trans hw.deriv)

theorem spatialContourZDerivative_right (n : ℕ) {u : ℝ} (hu : 0<u) :
    spatialContourZDerivative n ((Real.pi:ℂ)+(u:ℂ)*I)=-((deriv (axisLegendreW n) u:ℝ):ℂ) := by
  have ha := axis_restrict_hasDerivAt n hu Real.pi ⟨Real.pi_pos.le,le_rfl⟩
  have he : (fun v : ℝ => spatialContourZ n ((Real.pi:ℂ)+(v:ℂ)*I)) =ᶠ[𝓝 u]
      (fun v => -(axisLegendreW n v:ℂ)*I) :=
    (show ∀ᶠ v in 𝓝 u, 0<v from Ioi_mem_nhds hu).mono
      (fun _ hv => (spatialContourZ_right n hv).trans (by ring))
  have hw := (axisLegendreW_differentiableAt n hu).hasDerivAt.ofReal_comp.neg.mul_const I
  exact mul_right_cancel₀ Complex.I_ne_zero ((ha.deriv.symm.trans he.deriv_eq).trans hw.deriv)

end
end PersymmetricExtremals.Chains.SineContinuum
