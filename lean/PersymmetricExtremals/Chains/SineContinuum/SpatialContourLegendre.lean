import PersymmetricExtremals.Chains.SineContinuum.ComplexLegendreQBoundary
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter Polynomial
open scoped Topology
noncomputable section

/-- The closed upper strip with the two logarithmic corners removed. -/
def spatialContourClosedStrip : Set ℂ :=
  {θ | θ.re∈Icc (0:ℝ) Real.pi ∧ 0≤θ.im ∧ θ≠0 ∧ θ≠(Real.pi:ℂ)}

def spatialContourNeumannRatio (θ : ℂ) : ℂ := (Complex.cos θ+1)/(Complex.cos θ-1)

/-- Rotation moves the principal logarithm's slit away from the closed upper strip. -/
def spatialContourNeumannLog (θ : ℂ) : ℂ :=
  Complex.log (-I*spatialContourNeumannRatio θ)+(Real.pi/2:ℝ)*I

private abbrev contourRemainder (n : ℕ) : Polynomial ℂ :=
  (legendreLogRemainder n).map Complex.ofRealHom

def spatialContourQ (n : ℕ) (θ : ℂ) : ℂ :=
  (1/2:ℂ)*complexLegendre n (Complex.cos θ)*spatialContourNeumannLog θ -
    (contourRemainder n).eval (Complex.cos θ)

def spatialContourZ (n : ℕ) (θ : ℂ) : ℂ :=
  Complex.sin θ*spatialContourQ n θ^2

def spatialContourZDerivative (n : ℕ) : ℂ → ℂ := deriv (spatialContourZ n)

theorem spatialContour_cos_im (θ : ℂ) :
    (Complex.cos θ).im = -(Real.sin θ.re*Real.sinh θ.im) := by
  conv_lhs =>
    rw [← Complex.re_add_im θ,Complex.cos_add,Complex.cos_mul_I,Complex.sin_mul_I,
      ← Complex.ofReal_cos,← Complex.ofReal_cosh,← Complex.ofReal_sin,← Complex.ofReal_sinh]
  simp [Complex.mul_im,Complex.mul_re,Complex.sin_ofReal_re,Complex.sinh_ofReal_re]

theorem spatialContour_cos_axis (u : ℝ) :
    Complex.cos ((u:ℂ)*I) = (Real.cosh u:ℂ) := by
  rw [Complex.cos_mul_I,← Complex.ofReal_cosh]

theorem spatialContour_sin_axis (u : ℝ) :
    Complex.sin ((u:ℂ)*I) = (Real.sinh u:ℂ)*I := by
  rw [Complex.sin_mul_I,← Complex.ofReal_sinh]

theorem spatialContour_sin_ne_zero {θ : ℂ} (hθ : θ∈spatialContourClosedStrip) :
    Complex.sin θ≠0 := by
  rintro h
  obtain ⟨k,rfl⟩ := Complex.sin_eq_zero_iff.mp h
  have hre : ((k:ℂ)*(Real.pi:ℂ)).re = (k:ℝ)*Real.pi := by simp
  have hL : (0:ℝ)≤(k:ℝ)*Real.pi := hre ▸ hθ.1.1
  have hR : (k:ℝ)*Real.pi≤Real.pi := hre ▸ hθ.1.2
  have hk₀ : (0:ℤ)≤k := by
    exact_mod_cast (nonneg_of_mul_nonneg_left hL Real.pi_pos : (0:ℝ)≤(k:ℝ))
  have hk₁ : k≤1 := by
    have hK : (k:ℝ)≤(1:ℝ) := by
      by_contra! hk
      have h := mul_lt_mul_of_pos_right hk Real.pi_pos
      linarith only [h,hR]
    exact_mod_cast hK
  have hk : k=0 ∨ k=1 := by omega
  rcases hk with rfl|rfl
  · exact hθ.2.2.1 (by simp)
  · exact hθ.2.2.2 (by simp)

theorem spatialContour_cos_ne_one {θ : ℂ} (hθ : θ∈spatialContourClosedStrip) :
    Complex.cos θ≠1 := by
  intro h
  have he := Complex.sin_sq_add_cos_sq θ
  rw [h,one_pow,add_eq_right] at he
  exact spatialContour_sin_ne_zero hθ (eq_zero_of_pow_eq_zero he)

theorem spatialContour_cos_ne_neg_one {θ : ℂ} (hθ : θ∈spatialContourClosedStrip) :
    Complex.cos θ≠-1 := by
  intro h
  have he := Complex.sin_sq_add_cos_sq θ
  rw [h,show (-1:ℂ)^2=1 by norm_num,add_eq_right] at he
  exact spatialContour_sin_ne_zero hθ (eq_zero_of_pow_eq_zero he)

theorem spatialContourNeumannRatio_im_nonneg {θ : ℂ} (hθ : θ∈spatialContourClosedStrip) :
    0≤(spatialContourNeumannRatio θ).im := by
  unfold spatialContourNeumannRatio
  rw [complexLegendreRatio_im,spatialContour_cos_im]
  exact div_nonneg (by
    have hS := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.1 hθ.1.2
    have hH := Real.sinh_nonneg_iff.mpr hθ.2.1
    nlinarith only [mul_nonneg hS hH]) (normSq_nonneg _)

private theorem ratio_ne_zero {θ : ℂ} (hθ : θ∈spatialContourClosedStrip) :
    spatialContourNeumannRatio θ≠0 :=
  div_ne_zero (fun h => spatialContour_cos_ne_neg_one hθ (by linear_combination h))
    (sub_ne_zero.mpr (spatialContour_cos_ne_one hθ))

private theorem rotate_in_slit {r : ℂ} (hr : 0≤r.im) (hr0 : r≠0) :
    -I*r∈Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,neg_zero,zero_mul,neg_one_mul,zero_sub,neg_neg,zero_add]
  rcases hr.eq_or_lt with hz|hp
  · right
    intro h
    apply hr0
    apply Complex.ext
    · simpa only [Complex.zero_re,neg_eq_zero] using h
    · simpa only [Complex.zero_im] using hz.symm
  · exact Or.inl hp

theorem spatialContour_rotatedLog_eq_log {r : ℂ}
    (hr : 0<r.re ∨ 0≤r.im) (hr0 : r≠0) :
    Complex.log (-I*r)+(Real.pi/2:ℝ)*I=Complex.log r := by
  have hA : Complex.arg (-I)+Complex.arg r ∈ Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_neg_I]
    have h₁ := Complex.neg_pi_div_two_lt_arg_iff.mpr hr
    have h₂ := Complex.arg_le_pi r
    exact ⟨by linarith only [h₁],by linarith only [h₂,Real.pi_pos]⟩
  rw [Complex.log_mul (neg_ne_zero.mpr Complex.I_ne_zero) hr0 hA,Complex.log_neg_I]
  push_cast
  ring

theorem spatialContourNeumannLog_eq_log {θ : ℂ} (hθ : θ∈spatialContourClosedStrip) :
    spatialContourNeumannLog θ = Complex.log (spatialContourNeumannRatio θ) :=
  spatialContour_rotatedLog_eq_log (Or.inr (spatialContourNeumannRatio_im_nonneg hθ)) (ratio_ne_zero hθ)

theorem spatialContourNeumannRotated_inSlit {θ : ℂ} (hθ : θ∈spatialContourClosedStrip) :
    -I*spatialContourNeumannRatio θ∈Complex.slitPlane :=
  rotate_in_slit (spatialContourNeumannRatio_im_nonneg hθ) (ratio_ne_zero hθ)

theorem spatialContourNeumannLog_analyticAt {θ : ℂ} (hθ : θ∈spatialContourClosedStrip) :
    AnalyticAt ℂ spatialContourNeumannLog θ := by
  have hC : AnalyticAt ℂ Complex.cos θ := Complex.analyticOnNhd_cos θ (by trivial)
  have hr : AnalyticAt ℂ spatialContourNeumannRatio θ :=
    (hC.add analyticAt_const).div (hC.sub analyticAt_const)
      (sub_ne_zero.mpr (spatialContour_cos_ne_one hθ))
  exact ((analyticAt_const.mul hr).clog (spatialContourNeumannRotated_inSlit hθ)).add
    analyticAt_const

theorem spatialContourZ_analyticOnNhd (n : ℕ) :
    AnalyticOnNhd ℂ (spatialContourZ n) spatialContourClosedStrip := by
  intro θ hθ
  have hc : AnalyticAt ℂ Complex.cos θ := Complex.analyticOnNhd_cos θ (by trivial)
  have hs : AnalyticAt ℂ Complex.sin θ := Complex.analyticOnNhd_sin θ (by trivial)
  have hP : AnalyticAt ℂ (fun v => complexLegendre n (Complex.cos v)) θ :=
    hc.aeval_polynomial ((legendrePolynomial n).map Complex.ofRealHom)
  have hR : AnalyticAt ℂ (fun v => (contourRemainder n).eval (Complex.cos v)) θ :=
    hc.aeval_polynomial (contourRemainder n)
  exact hs.mul ((((analyticAt_const.mul hP).mul (spatialContourNeumannLog_analyticAt hθ)).sub hR).pow 2)

theorem spatialContourZDerivative_continuousOn (n : ℕ) :
    ContinuousOn (spatialContourZDerivative n) spatialContourClosedStrip :=
  ((spatialContourZ_analyticOnNhd n).deriv).continuousOn

theorem spatialContourQ_eq_neumann (n : ℕ) {θ : ℂ} (hθ : θ∈spatialContourClosedStrip)
    (hC : Complex.cos θ∈legendreCutDomain) :
    spatialContourQ n θ=complexLegendreQ n (Complex.cos θ) := by
  rw [spatialContourQ,spatialContourNeumannLog_eq_log hθ,complexLegendreQ_logarithm n hC]
  rfl

theorem spatialContourZ_eq_neumann (n : ℕ) {θ : ℂ} (hθ : θ∈spatialContourClosedStrip)
    (hC : Complex.cos θ∈legendreCutDomain) :
    spatialContourZ n θ=Complex.sin θ*complexLegendreQ n (Complex.cos θ)^2 := by
  rw [spatialContourZ,spatialContourQ_eq_neumann n hθ hC]

end
end PersymmetricExtremals.Chains.SineContinuum
