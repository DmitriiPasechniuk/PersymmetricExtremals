import PersymmetricExtremals.Chains.SineContinuum.ComplexEllipticCutContinuity

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter MeasureTheory Set
open scoped Interval Topology ComplexConjugate ComplexOrder

noncomputable section

theorem ellipticSqrt_real {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x:ℂ) = (Real.sqrt x:ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]

theorem ellipticSqrt_real_neg {x : ℝ} (hx : 0≤x) :
    Complex.sqrt (-(x:ℂ)) = I*(Real.sqrt x:ℂ) := by
  have h : (0:ℂ)≤(x:ℂ) := RCLike.nonneg_iff_exists_ofReal.mpr ⟨x,hx,rfl⟩
  rw [Complex.sqrt_neg_of_nonneg h, ellipticSqrt_real hx]

theorem complexEllipticF_conj {z : ℂ} (hz : z∈ellipticEulerDomain) :
    complexEllipticF (conj z)=conj (complexEllipticF z) := by
  rw [complexEllipticF_beta,complexEllipticF_beta,map_mul,map_inv₀,conj_ofReal,← integral_conj]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hQ : 1-z*(t:ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases hz with h | h
    · left
      simp only [sub_re,one_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      by_cases hz₀ : 0≤z.re
      · exact sub_pos.mpr ((mul_le_of_le_one_right hz₀ ht.2.le).trans_lt h)
      · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz₀) ht.1.le).trans_lt zero_lt_one)
    · right
      simp only [sub_im,one_im,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero h ht.1.ne')
  have hS : Complex.sqrt (1-conj z*(t:ℂ))=conj (Complex.sqrt (1-z*(t:ℂ))) := by
    rw [show 1-conj z*(t:ℂ) = conj (1-z*(t:ℂ)) by simp,Complex.sqrt,Complex.sqrt,
      Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi hQ)]
    simp only [map_inv₀,map_ofNat]
  simp only [complexEllipticBetaKernel,hS,map_mul,map_inv₀,conj_ofReal]

/-- The continuous upper-bank function, given by Schwarz reflection. -/
def complexEllipticFUpper (z : ℂ) : ℂ := conj (complexEllipticF (conj z))

theorem complexEllipticFUpper_eq {z : ℂ} (hz : z∈ellipticEulerDomain) :
    complexEllipticFUpper z=complexEllipticF z := by
  simp [complexEllipticFUpper,complexEllipticF_conj hz]

theorem complexEllipticF_continuousOn_lowerHalf :
    ContinuousOn complexEllipticF (ellipticLowerHalf \ {(1:ℂ)}) := by
  intro z hz
  by_cases h : z∈ellipticEulerDomain
  · exact (complexEllipticF_hasDerivAt h).continuousAt.continuousWithinAt
  · have H : ¬ (z.re<1 ∨ z.im≠0) := h
    have hIm : z.im=0 := not_ne_iff.mp (not_or.mp H).2
    have hR : 1<z.re := by
      refine lt_of_le_of_ne (le_of_not_gt (not_or.mp H).1) ?_
      intro he
      exact hz.2 (show z∈{(1:ℂ)} from Complex.ext he.symm hIm)
    exact (complexEllipticF_continuousWithinAt_lowerCut hz.1 hR).mono Set.sdiff_subset

theorem complexEllipticFUpper_continuousOn_upperHalf :
    ContinuousOn complexEllipticFUpper ({z : ℂ | 0≤z.im} \ {(1:ℂ)}) := by
  have hM : MapsTo (conj : ℂ → ℂ) ({z : ℂ | 0≤z.im} \ {(1:ℂ)})
      (ellipticLowerHalf \ {(1:ℂ)}) := by
    intro z hz
    refine ⟨by simpa [ellipticLowerHalf] using hz.1,?_⟩
    intro hc
    apply hz.2
    have he : conj z=(1:ℂ) := hc
    exact (conj_conj z).symm.trans (by rw [he,map_one])
  have hC := complexEllipticF_continuousOn_lowerHalf.comp Complex.continuous_conj.continuousOn hM
  exact Complex.continuous_conj.comp_continuousOn hC

private theorem ellipticCut_real_kernel {x u : ℝ} (hx : x∈Ioo 0 1) (hu : u∈Ioo 0 1) :
    complexEllipticBetaKernel (x:ℂ) u =
      (((Real.sqrt (u*(1-u)))⁻¹ * (Real.sqrt (1-x*u))⁻¹:ℝ):ℂ) := by
  have hU : 0≤1-x*u :=
    sub_nonneg.mpr ((mul_le_of_le_one_right hx.1.le hu.2.le).trans hx.2.le)
  have he : (1-(x:ℂ)*(u:ℂ))=((1-x*u:ℝ):ℂ) := by push_cast; rfl
  rw [complexEllipticBetaKernel,he,ellipticSqrt_real hU,ofReal_mul,ofReal_inv,ofReal_inv]

private theorem ellipticCut_left_value {x u : ℝ} (hx : 1<x) (hu : u∈Ioo 0 1) :
    ellipticCutLeftKernel (x:ℂ) u=(Real.sqrt x⁻¹:ℂ)*
      complexEllipticBetaKernel (x⁻¹:ℝ) u := by
  have hx₀ : 0<x := zero_lt_one.trans hx
  let r := x⁻¹
  have hr : 0<r := inv_pos.mpr hx₀
  have hr₁ : r<1 := (inv_lt_one₀ hx₀).mpr hx
  have hprod : 0<1-r*u :=
    sub_pos.mpr ((mul_le_of_le_one_right hr.le hu.2.le).trans_lt hr₁)
  have hR : 1-(x:ℂ)*((r*u:ℝ):ℂ)=((1-u:ℝ):ℂ) := by
    have he : x*(r*u)=u := by rw [← mul_assoc,mul_inv_cancel₀ hx₀.ne',one_mul]
    exact_mod_cast (show 1-x*(r*u)=1-u by rw [he])
  change r • complexEllipticBetaKernel (x:ℂ) (r*u)=_ 
  rw [complexEllipticBetaKernel,hR,ellipticSqrt_real (sub_nonneg.mpr hu.2.le),
    ellipticCut_real_kernel ⟨hr,hr₁⟩ hu,Complex.real_smul]
  rw [Real.sqrt_mul (mul_nonneg hr.le hu.1.le),Real.sqrt_mul hr.le,
    Real.sqrt_mul hu.1.le]
  push_cast
  have ht := Real.sq_sqrt hr.le
  norm_cast
  field_simp [(Real.sqrt_pos_of_pos hr).ne',(Real.sqrt_pos_of_pos hu.1).ne',
    (Real.sqrt_pos_of_pos (sub_pos.mpr hu.2)).ne',(Real.sqrt_pos_of_pos hprod).ne']
  simpa only [r,one_div,pow_two] using ht.symm

private theorem ellipticCut_right_value {x u : ℝ} (hx : 1<x) (hu : u∈Ioo 0 1) :
    ellipticCutRightKernel (x:ℂ) u=-(I*(Real.sqrt x⁻¹:ℂ))*
      complexEllipticBetaKernel ((1-x⁻¹:ℝ):ℂ) u := by
  have hx₀ : 0<x := zero_lt_one.trans hx
  let r := x⁻¹
  let q := 1-r
  let t := 1-q*u
  have hr : 0<r := inv_pos.mpr hx₀
  have hr₁ : r<1 := (inv_lt_one₀ hx₀).mpr hx
  have hq : 0<q := sub_pos.mpr hr₁
  have hq₁ : q<1 := sub_lt_self 1 hr
  have ht : 0<t := sub_pos.mpr ((mul_le_of_le_one_right hq.le hu.2.le).trans_lt hq₁)
  have hb : 0<x-1 := sub_pos.mpr hx
  have hxR : x*r=1 := mul_inv_cancel₀ hx₀.ne'
  have he : x*t-1=(x-1)*(1-u) := by
    dsimp only [t,q]
    linear_combination u*hxR
  have hR : 1-(x:ℂ)*(t:ℂ)= -(((x-1)*(1-u):ℝ):ℂ) := by
    exact_mod_cast (show 1-x*t = -((x-1)*(1-u)) by linarith only [he])
  have hX : (x-1)*r=q := by
    dsimp [q]
    linarith only [hxR]
  have hs : Real.sqrt (x-1) * Real.sqrt r = Real.sqrt q := by
    rw [← Real.sqrt_mul hb.le,hX]
  have hT : t*(1-t)=t*q*u := by dsimp [t]; ring
  change q • complexEllipticBetaKernel (x:ℂ) t = -(I*(Real.sqrt r:ℂ))*_
  rw [complexEllipticBetaKernel,hT,hR,ellipticSqrt_real_neg (mul_nonneg hb.le (sub_nonneg.mpr hu.2.le)),
    ellipticCut_real_kernel ⟨hq,hq₁⟩ hu,Complex.real_smul]
  rw [Real.sqrt_mul (mul_nonneg ht.le hq.le),Real.sqrt_mul ht.le,
    Real.sqrt_mul hb.le,Real.sqrt_mul hu.1.le]
  change _ = -(I*(Real.sqrt r:ℂ))*↑((Real.sqrt u*Real.sqrt (1-u))⁻¹*(Real.sqrt t)⁻¹)
  push_cast
  have hqS := Real.sq_sqrt hq.le
  have hcomp : (Real.sqrt (x-1):ℂ)*(Real.sqrt r:ℂ)=(Real.sqrt q:ℂ) := by exact_mod_cast hs
  have hqSq : (Real.sqrt q:ℂ)^2=(q:ℂ) := by exact_mod_cast hqS
  have hzero : I ≠ 0 := I_ne_zero
  simp only [mul_inv,Complex.inv_I]
  field_simp [hzero,Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos ht).ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hq).ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hu.1).ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (sub_pos.mpr hu.2)).ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hb).ne']
  linear_combination (Real.sqrt q:ℂ)*hcomp + hqSq

/-- The Euler boundary value at (x>1) when approached from below. -/
theorem complexEllipticF_lower_value {x : ℝ} (hx : 1<x) :
    complexEllipticF (x:ℂ) = (Real.sqrt x⁻¹:ℂ) *
      ((hypergeometricF x⁻¹:ℂ)-I*(hypergeometricF (1-x⁻¹):ℂ)) := by
  have hx₀ : 0<x := zero_lt_one.trans hx
  have hr : 0<x⁻¹ := inv_pos.mpr hx₀
  have hr₁ : x⁻¹<1 := (inv_lt_one₀ hx₀).mpr hx
  have hq : 0<1-x⁻¹ := sub_pos.mpr hr₁
  have hq₁ : 1-x⁻¹<1 := sub_lt_self 1 hr
  rw [complexEllipticF_cut_split (by simpa : 1<(x:ℂ).re), setIntegral_congr_fun measurableSet_Ioo
      (fun u hu => ellipticCut_left_value hx hu),setIntegral_congr_fun measurableSet_Ioo
      (fun u hu => ellipticCut_right_value hx hu),integral_const_mul,integral_const_mul]
  rw [← complexEllipticF_ofReal hr.le hr₁,← complexEllipticF_ofReal hq.le hq₁,
    complexEllipticF_beta,complexEllipticF_beta]
  ring

/-- Euler's change of variable (t↦1-t) at a negative real parameter. -/
theorem complexEllipticF_negative_value {x : ℝ} (hx : 1<x) :
    complexEllipticF ((1-x:ℝ):ℂ) = (Real.sqrt x⁻¹:ℂ) *
      (hypergeometricF (1-x⁻¹):ℂ) := by
  have hx₀ : 0<x := zero_lt_one.trans hx
  let r := x⁻¹
  let q := 1-r
  have hr : 0<r := inv_pos.mpr hx₀
  have hr₁ : r<1 := (inv_lt_one₀ hx₀).mpr hx
  have hq : 0<q := sub_pos.mpr hr₁
  have hq₁ : q<1 := sub_lt_self 1 hr
  have hqr : x*q=x-1 := by dsimp [q,r]; rw [mul_sub,mul_one,mul_inv_cancel₀ hx₀.ne']
  have hX : (Real.sqrt x:ℂ)⁻¹=(Real.sqrt r:ℂ) := by
    rw [← Complex.ofReal_inv,Real.sqrt_inv]
  have hE (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
      complexEllipticBetaKernel ((1-x:ℝ):ℂ) (1-t)=
        (Real.sqrt r:ℂ)*complexEllipticBetaKernel (q:ℂ) t := by
    have hc : 0<1-q*t :=
      sub_pos.mpr ((mul_le_of_le_one_right hq.le ht.2.le).trans_lt hq₁)
    have hA : 1-((1-x:ℝ):ℂ)*((1-t:ℝ):ℂ)=((x*(1-q*t):ℝ):ℂ) := by
      exact_mod_cast (show 1-(1-x)*(1-t)=x*(1-q*t) by linear_combination t*hqr)
    rw [complexEllipticBetaKernel,hA,ellipticSqrt_real (mul_nonneg hx₀.le hc.le),
      Real.sqrt_mul hx₀.le,show (1-t)*(1-(1-t))=t*(1-t) by ring,
      complexEllipticBetaKernel,show 1-(q:ℂ)*(t:ℂ)=((1-q*t:ℝ):ℂ) by push_cast; rfl,
      ellipticSqrt_real hc.le,ofReal_mul,mul_inv,hX]
    ring
  rw [complexEllipticF_beta,← complexEllipticF_ofReal hq.le hq₁,complexEllipticF_beta]
  have hS : (∫ t in Ioo (0:ℝ) 1, complexEllipticBetaKernel ((1-x:ℝ):ℂ) t) =
      ∫ t in Ioo (0:ℝ) 1, complexEllipticBetaKernel ((1-x:ℝ):ℂ) (1-t) := by
    rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  rw [hS,setIntegral_congr_fun measurableSet_Ioo hE,integral_const_mul]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
