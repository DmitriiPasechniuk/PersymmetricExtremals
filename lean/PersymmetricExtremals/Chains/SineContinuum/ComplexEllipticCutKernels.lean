import PersymmetricExtremals.Chains.SineContinuum.ComplexEllipticBeta
import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelInversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace PersymmetricExtremals.Chains.SineContinuum

open MeasureTheory Set Filter Complex
open scoped Interval Topology

noncomputable section

/-- The closed lower half-plane uses the principal square root of
`1-zt` on the closed upper half-plane. -/
def ellipticLowerHalf : Set ℂ := {z | z.im ≤ 0}

theorem ellipticSqrt_norm (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  unfold Complex.sqrt
  rw [show (2:ℂ)=((2:ℕ):ℂ) by norm_num,Complex.norm_cpow_inv_nat,Real.sqrt_eq_rpow]
  norm_num

private theorem ellipticSqrt_upper_formula {z : ℂ} (hz : 0 ≤ z.im) :
    Complex.sqrt z = (Real.sqrt ((‖z‖+z.re)/2):ℂ) +
      (Real.sqrt ((‖z‖-z.re)/2):ℂ)*I := by
  rw [Complex.sqrt_eq_real_add_ite,ite_eq_left hz,one_mul]

theorem ellipticSqrt_continuousOn_closedUpper :
    ContinuousOn Complex.sqrt {z : ℂ | 0 ≤ z.im} := by
  have hc : Continuous (fun z : ℂ => (Real.sqrt ((‖z‖+z.re)/2):ℂ) +
      (Real.sqrt ((‖z‖-z.re)/2):ℂ)*I) := by fun_prop
  exact hc.continuousOn.congr (fun _ hz => ellipticSqrt_upper_formula hz)

theorem ellipticSqrt_measurable : Measurable Complex.sqrt := by
  have h₁ : Measurable (fun z : ℂ => (Real.sqrt ((‖z‖+z.re)/2):ℂ) +
      (Real.sqrt ((‖z‖-z.re)/2):ℂ)*I) := by fun_prop
  have h₂ : Measurable (fun z : ℂ => (Real.sqrt ((‖z‖+z.re)/2):ℂ) -
      (Real.sqrt ((‖z‖-z.re)/2):ℂ)*I) := by fun_prop
  have hS : MeasurableSet {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const continuous_im |>.measurableSet
  have hEq : Complex.sqrt =
      fun z : ℂ => if 0≤z.im then
        (Real.sqrt ((‖z‖+z.re)/2):ℂ)+(Real.sqrt ((‖z‖-z.re)/2):ℂ)*I
      else (Real.sqrt ((‖z‖+z.re)/2):ℂ)-(Real.sqrt ((‖z‖-z.re)/2):ℂ)*I := by
    funext z
    by_cases hz : 0≤z.im
    · rw [ellipticSqrt_upper_formula hz,ite_eq_left hz]
    · rw [Complex.sqrt_eq_real_add_ite,ite_eq_right hz,ite_eq_right hz,neg_one_mul,neg_mul]
      exact (sub_eq_add_neg _ _).symm
  rw [hEq]
  exact h₁.ite hS h₂

theorem complexEllipticBetaKernel_measurable (z : ℂ) : Measurable (complexEllipticBetaKernel z) := by
  have h₁ : Measurable (fun t : ℝ => ((Real.sqrt (t*(1-t)):ℝ):ℂ)) := by fun_prop
  have h₂ : Measurable (fun t : ℝ => 1-z*(t:ℂ)) := by fun_prop
  exact h₁.inv.mul ((ellipticSqrt_measurable.comp h₂).inv)

theorem complexEllipticBetaKernel_norm (z : ℂ) (t : ℝ) :
    ‖complexEllipticBetaKernel z t‖ =
      (Real.sqrt (t*(1-t)))⁻¹ * (Real.sqrt ‖1-z*(t:ℂ)‖)⁻¹ := by
  simp only [complexEllipticBetaKernel,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),ellipticSqrt_norm]

/-- Both singularities are fixed at the endpoints after splitting the integral
at the real turning point `1/z.re`. -/
def ellipticCutLeftKernel (z : ℂ) (u : ℝ) : ℂ :=
  (z.re⁻¹:ℝ) • complexEllipticBetaKernel z (z.re⁻¹*u)

def ellipticCutRightKernel (z : ℂ) (u : ℝ) : ℂ :=
  (1-z.re⁻¹) • complexEllipticBetaKernel z (1-(1-z.re⁻¹)*u)

theorem ellipticCutLeftKernel_measurable (z : ℂ) : Measurable (ellipticCutLeftKernel z) := by
  unfold ellipticCutLeftKernel
  have h : Measurable (fun u : ℝ => z.re⁻¹*u) := by fun_prop
  exact ((complexEllipticBetaKernel_measurable z).comp h).const_smul (z.re⁻¹:ℝ)

theorem ellipticCutRightKernel_measurable (z : ℂ) : Measurable (ellipticCutRightKernel z) := by
  unfold ellipticCutRightKernel
  have h : Measurable (fun u : ℝ => 1-(1-z.re⁻¹)*u) := by fun_prop
  exact ((complexEllipticBetaKernel_measurable z).comp h).const_smul ((1-z.re⁻¹):ℝ)

private theorem ellipticSqrt_inv_mul_bound {a c d u : ℝ} {w : ℂ}
    (hu : u ∈ Ioo 0 1) (hc : 0<c) (hd : 0<d)
    (hA : c*u ≤ a) (hW : d*(1-u) ≤ ‖w‖) :
    (Real.sqrt a)⁻¹ * (Real.sqrt ‖w‖)⁻¹ ≤
      (Real.sqrt (c*d))⁻¹ * (Real.sqrt (u*(1-u)))⁻¹ := by
  have hU : 0 < u := hu.1
  have hV : 0 < 1-u := sub_pos.mpr hu.2
  have hAc : 0 < c*u := mul_pos hc hU
  have hWc : 0 < d*(1-u) := mul_pos hd hV
  have h₁ := inv_anti₀ (Real.sqrt_pos.2 hAc) (Real.sqrt_le_sqrt hA)
  have h₂ := inv_anti₀ (Real.sqrt_pos.2 hWc) (Real.sqrt_le_sqrt hW)
  have h := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  refine h.trans_eq ?_
  rw [Real.sqrt_mul hc.le u,Real.sqrt_mul hd.le (1-u),
    Real.sqrt_mul hc.le d,Real.sqrt_mul hU.le (1-u)]
  simp only [mul_inv]
  ring

/-- A beta weight dominates both rescaled integrands on a fixed compact
range of the real turning point. The majorant is independent of the
imaginary part and therefore applies up to the cut. -/
theorem ellipticCut_kernels_norm_bound {z : ℂ} {A B u : ℝ}
    (hA : 1<A) (hB : A≤z.re) (hzB : z.re≤B) (hu : u∈Ioo 0 1) :
    let c := B⁻¹*(1-A⁻¹)
    ‖ellipticCutLeftKernel z u‖ ≤
      (Real.sqrt c)⁻¹*(Real.sqrt (u*(1-u)))⁻¹ ∧
    ‖ellipticCutRightKernel z u‖ ≤
      (Real.sqrt (c*(A-1)))⁻¹*(Real.sqrt (u*(1-u)))⁻¹ := by
  let r := z.re⁻¹
  let c := B⁻¹*(1-A⁻¹)
  have hz : 1<z.re := hA.trans_le hB
  have hBp : 0<B := zero_lt_one.trans (hz.trans_le hzB)
  have hAp : 0<A := zero_lt_one.trans hA
  have hr : 0<r := inv_pos.mpr (zero_lt_one.trans hz)
  have hr₁ : r<1 := (inv_lt_one₀ (zero_lt_one.trans hz)).mpr hz
  have hAu : A⁻¹<1 := (inv_lt_one₀ hAp).mpr hA
  have hBr : B⁻¹≤r := inv_anti₀ (zero_lt_one.trans hz) hzB
  have hrA : r≤A⁻¹ := inv_anti₀ hAp hB
  have hc : 0<c := mul_pos (inv_pos.mpr hBp) (sub_pos.mpr hAu)
  have hc' : c≤r*(1-r) :=
    mul_le_mul hBr (sub_le_sub_left hrA _) (sub_nonneg.mpr hAu.le) hr.le
  have hu0 := hu.1
  have hu1 := hu.2
  let l := r*u
  let t := 1-(1-r)*u
  have hL : c*u≤l*(1-l) := by
    calc
      _ ≤ (r*(1-r))*u := mul_le_mul_of_nonneg_right hc' hu0.le
      _ = l*(1-r) := by unfold l; ring
      _ ≤ l*(1-l) := mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_of_le_one_right hr.le hu1.le) _) (by unfold l; positivity)
  have hR : c*u≤t*(1-t) := by
    calc
      _ ≤ (r*(1-r))*u := mul_le_mul_of_nonneg_right hc' hu0.le
      _ = r*(1-t) := by unfold t; ring
      _ ≤ t*(1-t) := mul_le_mul_of_nonneg_right (by
          unfold t
          linarith [mul_le_of_le_one_right (sub_nonneg.mpr hr₁.le) hu1.le])
        (by unfold t; have h := mul_nonneg (sub_nonneg.mpr hr₁.le) hu0.le; linarith)
  have hzr : z.re*r=1 := mul_inv_cancel₀ (zero_lt_one.trans hz).ne'
  have hL' : 1-u≤‖1-z*(l:ℂ)‖ := by
    have h := Complex.re_le_norm (1-z*(l:ℂ))
    simp only [sub_re,one_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at h
    have he : z.re*l=u := by unfold l; rw [← mul_assoc,hzr,one_mul]
    rwa [he] at h
  have hR' : (A-1)*(1-u)≤‖1-z*(t:ℂ)‖ := by
    have h : -(1-z*(t:ℂ)).re≤‖1-z*(t:ℂ)‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    simp only [sub_re,one_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at h
    have he : -(1-z.re*t)=(z.re-1)*(1-u) := by
      unfold t
      linear_combination u*hzr
    rw [he] at h
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hB _) (sub_nonneg.mpr hu1.le)).trans h
  have hFirst := ellipticSqrt_inv_mul_bound hu hc zero_lt_one hL (by simpa using hL')
  have hSecond := ellipticSqrt_inv_mul_bound hu hc (sub_pos.mpr hA) hR hR'
  change ‖r • complexEllipticBetaKernel z l‖ ≤ _ ∧
    ‖(1-r) • complexEllipticBetaKernel z t‖ ≤ _
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hr₁),complexEllipticBetaKernel_norm,complexEllipticBetaKernel_norm]
  constructor
  · exact (mul_le_of_le_one_left (by positivity) hr₁.le).trans (by simpa only [mul_one] using hFirst)
  · exact (mul_le_of_le_one_left (by positivity) (sub_le_self _ hr.le)).trans hSecond

end
end PersymmetricExtremals.Chains.SineContinuum
