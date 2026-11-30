import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import PersymmetricExtremals.Chains.SineContinuum.SpatialMidpointGamma

namespace PersymmetricExtremals.Chains.SineContinuum

open Real MeasureTheory Set
open scoped Real Interval ENNReal

noncomputable section

/-- The real integrand in the complete elliptic integral with parameter (p). -/
def spatialEllipticDensity (p φ : ℝ) : ℝ := 1/sqrt (1-p*sin φ^2)

private theorem spatialElliptic_denominator_pos {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) (φ : ℝ) :
    0 < 1-p*sin φ^2 := by
  have hφ : sin φ^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq φ,sq_nonneg (cos φ)]
  have h := mul_le_of_le_one_right hp.1.le hφ
  linarith [hp.2]

private theorem spatialEllipticDensity_pos {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) (φ : ℝ) :
    0 < spatialEllipticDensity p φ := by
  unfold spatialEllipticDensity
  exact one_div_pos.mpr (sqrt_pos.mpr (spatialElliptic_denominator_pos hp φ))

private theorem spatialEllipticDensity_continuous {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    Continuous (spatialEllipticDensity p) := by
  unfold spatialEllipticDensity
  exact continuous_const.div (by fun_prop) fun φ =>
    (sqrt_pos.mpr (spatialElliptic_denominator_pos hp φ)).ne'

private theorem spatialEllipticDensity_bound {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) (φ : ℝ) :
    spatialEllipticDensity p φ ≤ 1/sqrt (1-p) := by
  have hφ : sin φ^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq φ,sq_nonneg (cos φ)]
  have hh := mul_le_of_le_one_right hp.1.le hφ
  unfold spatialEllipticDensity
  exact one_div_le_one_div_of_le (sqrt_pos.mpr (sub_pos.mpr hp.2))
    (sqrt_le_sqrt (by linarith))

private theorem spatialElliptic_log_eq {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) (φ : ℝ) :
    log (spatialEllipticDensity p φ) = -(1/2)*log (1-p*sin φ^2) := by
  rw [spatialEllipticDensity,one_div,log_inv,sqrt_eq_rpow,
    log_rpow (spatialElliptic_denominator_pos hp φ)]
  ring

theorem spatialEllipticDensity_logConvex (φ : ℝ) :
    ConvexOn ℝ (Ioo (0:ℝ) 1) (fun p => log (spatialEllipticDensity p φ)) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro p hp q hq a b ha hb hab
  have hmid : a*p+b*q∈Ioo (0:ℝ) 1 := by
    simpa only [smul_eq_mul] using convex_Ioo _ _ hp hq ha hb hab
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1-p*sin φ^2∈Ioi (0:ℝ) from spatialElliptic_denominator_pos hp φ)
    (show 1-q*sin φ^2∈Ioi (0:ℝ) from spatialElliptic_denominator_pos hq φ) ha hb hab
  simp only [smul_eq_mul] at h
  rw [show a*(1-p*sin φ^2)+b*(1-q*sin φ^2) =
      1-(a*p+b*q)*sin φ^2 by linear_combination hab] at h
  change log (spatialEllipticDensity (a*p+b*q) φ) ≤
    a*log (spatialEllipticDensity p φ)+b*log (spatialEllipticDensity q φ)
  rw [spatialElliptic_log_eq hmid,spatialElliptic_log_eq hp,spatialElliptic_log_eq hq]
  linarith

theorem spatialHypergeometric_integral {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    hypergeometricF p = (2/π)*(∫ φ in (0:ℝ)..(π/2), spatialEllipticDensity p φ) := by
  have hk := ellipticK_parameter_eq_F hp.1.le hp.2
  change (∫ φ in (0:ℝ)..(π/2), spatialEllipticDensity p φ) =
    (π/2)*hypergeometricF p at hk
  rw [hk,← mul_assoc,show 2/π*(π/2)=1 by field_simp [pi_ne_zero],one_mul]

private theorem spatialHypergeometric_rpow_convex {p q a b : ℝ}
    (hp : p∈Ioo (0:ℝ) 1) (hq : q∈Ioo (0:ℝ) 1)
    (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    hypergeometricF (a*p+b*q) ≤ hypergeometricF p^a*hypergeometricF q^b := by
  let μ := volume.restrict (Ioc (0:ℝ) (π/2))
  let _ : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc _ _
  let f (p a θ : ℝ) := spatialEllipticDensity p θ ^ a
  have H {p a : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
      Continuous (f p a) := by
    unfold f
    exact (spatialEllipticDensity_continuous hp).rpow_const
      (fun φ => Or.inl (spatialEllipticDensity_pos hp φ).ne')
  have Hmem {p a : ℝ} (hp : p∈Ioo (0:ℝ) 1) (ha : 0≤a) :
      MemLp (f p a) (ENNReal.ofReal (1/a)) μ := by
    refine MemLp.of_bound (H hp).aestronglyMeasurable ((1/sqrt (1-p))^a) ?_
    exact ae_of_all _ fun φ => by
      change ‖spatialEllipticDensity p φ^a‖ ≤ _
      rw [Real.norm_of_nonneg (rpow_nonneg (spatialEllipticDensity_pos hp φ).le _)]
      exact rpow_le_rpow (spatialEllipticDensity_pos hp φ).le (spatialEllipticDensity_bound hp φ) ha
  have Hpos {p a : ℝ} (hp : p∈Ioo (0:ℝ) 1) : 0 ≤ᵐ[μ] f p a :=
    ae_of_all _ fun φ => rpow_nonneg (spatialEllipticDensity_pos hp φ).le _
  have hmid : a*p+b*q∈Ioo (0:ℝ) 1 := by
    simpa only [smul_eq_mul] using convex_Ioo _ _ hp hq ha.le hb.le hab
  have hpoint (φ : ℝ) : spatialEllipticDensity (a*p+b*q) φ ≤ f p a φ*f q b φ := by
    have h := (spatialEllipticDensity_logConvex φ).2 hp hq ha.le hb.le hab
    apply (log_le_log_iff (spatialEllipticDensity_pos hmid φ)
      (mul_pos (rpow_pos_of_pos (spatialEllipticDensity_pos hp φ) _)
        (rpow_pos_of_pos (spatialEllipticDensity_pos hq φ) _))).mp
    change _ ≤ log (spatialEllipticDensity p φ^a*spatialEllipticDensity q φ^b)
    rw [log_mul (rpow_pos_of_pos (spatialEllipticDensity_pos hp φ) _).ne'
      (rpow_pos_of_pos (spatialEllipticDensity_pos hq φ) _).ne',
      log_rpow (spatialEllipticDensity_pos hp φ),log_rpow (spatialEllipticDensity_pos hq φ)]
    exact h
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg (holderConjugate_one_div ha hb hab)
    (Hpos hp) (Hpos hq) (Hmem hp ha.le) (Hmem hq hb.le)
  have hpow {p a : ℝ} (hp : p∈Ioo (0:ℝ) 1) (ha : 0<a) :
      (fun φ => f p a φ^(1/a)) = spatialEllipticDensity p := by
    funext φ
    unfold f
    rw [← rpow_mul (spatialEllipticDensity_pos hp φ).le,
      show a*(1/a)=1 by field_simp [ha.ne'],rpow_one]
  rw [hpow hp ha,hpow hq hb] at hs
  simp only [one_div_div,div_one] at hs
  have hI : (∫ φ, spatialEllipticDensity (a*p+b*q) φ ∂μ) ≤
      (∫ φ, spatialEllipticDensity p φ ∂μ)^a*(∫ φ, spatialEllipticDensity q φ ∂μ)^b := by
    refine (integral_mono ?_ ?_ hpoint).trans hs
    · exact (spatialEllipticDensity_continuous hmid).integrableOn_Ioc
    · exact ((H hp).mul (H hq)).integrableOn_Ioc
  have hExp (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) :
      hypergeometricF p = (2/π)*(∫ φ, spatialEllipticDensity p φ ∂μ) := by
    rw [spatialHypergeometric_integral hp,intervalIntegral.integral_of_le (by positivity)]
  rw [hExp _ hmid,hExp _ hp,hExp _ hq]
  have hA0 : 0 ≤ (∫ φ, spatialEllipticDensity p φ ∂μ) :=
    integral_nonneg fun φ => (spatialEllipticDensity_pos hp φ).le
  have hB0 : 0 ≤ (∫ φ, spatialEllipticDensity q φ ∂μ) :=
    integral_nonneg fun φ => (spatialEllipticDensity_pos hq φ).le
  rw [mul_rpow (by positivity) hA0,mul_rpow (by positivity) hB0]
  have hc : (2/π)^a*(2/π)^b = 2/π := by rw [← rpow_add (by positivity),hab,rpow_one]
  calc
    _ ≤ (2/π)*((∫ φ, spatialEllipticDensity p φ ∂μ)^a*
      (∫ φ, spatialEllipticDensity q φ ∂μ)^b) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = ((2/π)^a*(2/π)^b)*((∫ φ, spatialEllipticDensity p φ ∂μ)^a*
      (∫ φ, spatialEllipticDensity q φ ∂μ)^b) := by rw [hc]
    _ = _ := by ring

theorem spatialHypergeometric_logConvex :
    ConvexOn ℝ (Ioo (0:ℝ) 1) (fun p => log (hypergeometricF p)) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro p hp q hq a b ha hb hab
  rcases ha.eq_or_lt with rfl|ha
  · simp [show b=1 by linarith]
  rcases hb.eq_or_lt with rfl|hb
  · simp [show a=1 by linarith]
  have hmid : a*p+b*q∈Ioo (0:ℝ) 1 := by
    simpa only [smul_eq_mul] using convex_Ioo _ _ hp hq ha.le hb.le hab
  have hf (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) : 0 < hypergeometricF p :=
    hypergeometricF_pos (Ioo_subset_Ico_self hp)
  have h := log_le_log (hf _ hmid) (spatialHypergeometric_rpow_convex hp hq ha hb hab)
  rw [log_mul (rpow_pos_of_pos (hf p hp) _).ne' (rpow_pos_of_pos (hf q hq) _).ne',
    log_rpow (hf p hp),log_rpow (hf q hq)] at h
  exact h

theorem spatialHypergeometric_midpoint_lower {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    hypergeometricF (1/2)^2 ≤ hypergeometricF p*hypergeometricF (1-p) := by
  have hq : 1-p∈Ioo (0:ℝ) 1 := ⟨by linarith [hp.2],by linarith [hp.1]⟩
  have h := spatialHypergeometric_rpow_convex hp hq (a:=1/2) (b:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (1/2:ℝ)*p+1/2*(1-p)=1/2 by ring,← sqrt_eq_rpow,← sqrt_eq_rpow] at h
  have hh : 0 < hypergeometricF (1/2) := hypergeometricF_pos (by norm_num : (1/2:ℝ)∈Ico 0 1)
  have H := pow_le_pow_left₀ hh.le h 2
  rwa [mul_pow,sq_sqrt (hypergeometricF_pos (Ioo_subset_Ico_self hp)).le,
    sq_sqrt (hypergeometricF_pos (Ioo_subset_Ico_self hq)).le] at H

theorem spatialCanonicalStar_gamma_lower {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    π^4/(16*Gamma (3/4)^8) ≤ (π/4*hypergeometricF p*hypergeometricF (1-p))^2 := by
  have h := spatialHypergeometric_midpoint_lower hp
  rw [spatial_hypergeometric_midpoint] at h
  have h₀ : 0≤π/Gamma (3/4)^4 := by positivity
  have hπ := mul_le_mul_of_nonneg_left h (show 0≤π/4 by positivity)
  have hh := pow_le_pow_left₀ (mul_nonneg (by positivity : (0:ℝ)≤π/4) h₀) hπ 2
  convert hh using 1 <;> ring

theorem spatial_gamma_eighth_equal :
    π^4/(16*Gamma (3/4)^8) = Gamma (1/4)^8/(256*π^4) := by
  have hf := congrArg (fun x : ℝ => x^8) spatial_gamma_quarter_reflection
  have hs : (sqrt 2)^8=16 := by
    rw [show (sqrt 2)^8=((sqrt 2)^2)^4 by ring,sq_sqrt (by norm_num)]
    norm_num
  simp only [mul_pow,hs] at hf
  field_simp [(Gamma_pos_of_pos (by norm_num : (0:ℝ)<3/4)).ne',pi_ne_zero]
  linear_combination -16*hf

end
end PersymmetricExtremals.Chains.SineContinuum
