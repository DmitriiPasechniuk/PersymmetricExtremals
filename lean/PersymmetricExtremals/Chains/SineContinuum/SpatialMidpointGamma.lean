import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PersymmetricExtremals.Chains.SineContinuum.LegendreCurvePeriods

namespace PersymmetricExtremals.Chains.SineContinuum

open Real MeasureTheory Set
open scoped Real Interval

noncomputable section

private def midpointBetaMap (u : ℝ) : ℝ := 2*sqrt u/(1+sqrt u)

private def midpointBetaDensity (u : ℝ) : ℝ := u^(-(3/4):ℝ)*(1-u)^(-(1/2):ℝ)

private theorem midpointBetaMap_image :
    midpointBetaMap '' Ioo (0:ℝ) 1 = Ioo (0:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    have h₀ : 0 < sqrt u := sqrt_pos.mpr hu.1
    have h₁ : sqrt u < 1 := by
      have h := sqrt_lt_sqrt hu.1.le hu.2
      rwa [sqrt_one] at h
    change 0 < 2*sqrt u/(1+sqrt u) ∧ 2*sqrt u/(1+sqrt u)<1
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  · intro hx
    let s := x/(2-x)
    have hD : 0 < 2-x := by linarith [hx.2]
    have hs : 0 < s := div_pos hx.1 hD
    have ht : s < 1 := (div_lt_one hD).mpr (by linarith [hx.2])
    refine ⟨s^2,⟨sq_pos_of_pos hs,by nlinarith [mul_pos (sub_pos.mpr ht) (show 0<1+s by positivity)]⟩,?_⟩
    rw [midpointBetaMap,sqrt_sq hs.le]
    unfold s
    field_simp [hD.ne']
    ring

private theorem midpointBetaMap_injOn : InjOn midpointBetaMap (Ioo (0:ℝ) 1) := by
  apply StrictMonoOn.injOn
  intro a ha b _ hab
  have h := sqrt_lt_sqrt ha.1.le hab
  unfold midpointBetaMap
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [h]

private theorem midpointBetaMap_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt midpointBetaMap (1/(sqrt u*(1+sqrt u)^2)) u := by
  have h := hasDerivAt_sqrt hu.ne'
  have hden : 1+sqrt u ≠ 0 := by positivity
  have hD := (h.const_mul 2).div (h.const_add 1) hden
  convert hD using 1
  · funext x
    rfl
  · field_simp [(sqrt_pos.mpr hu).ne',hden]
    ring

private theorem midpointBeta_density_square {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    midpointBetaDensity u^2 = 1/((sqrt u)^3*(1-u)) := by
  have hsq : u^(3/2:ℝ)=(sqrt u)^3 := by
    rw [sqrt_eq_rpow,← rpow_mul_natCast hu.1.le]
    congr 1
    norm_num
  rw [midpointBetaDensity,mul_pow,← rpow_mul_natCast hu.1.le,
    ← rpow_mul_natCast (sub_nonneg.mpr hu.2.le),
    show (-(3/4):ℝ)*(2:ℕ)=-(3/2) by norm_num,
    show (-(1/2):ℝ)*(2:ℕ)=-1 by norm_num,
    rpow_neg hu.1.le,rpow_neg (sub_nonneg.mpr hu.2.le),rpow_one,hsq,
    ← mul_inv_rev,mul_comm,one_div]

private theorem midpointBeta_change_integrand {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    |1/(sqrt u*(1+sqrt u)^2)| * legendreCurveIntegrand (1/2) (midpointBetaMap u) =
      (1/sqrt 2)*midpointBetaDensity u := by
  let s := sqrt u
  have hs : 0 < s := sqrt_pos.mpr hu.1
  have hs₁ : s < 1 := by
    have h := sqrt_lt_sqrt hu.1.le hu.2
    simpa only [s,sqrt_one] using h
  have hd : 0 < 1+s := by positivity
  have hR : midpointBetaMap u*(1-midpointBetaMap u)*(1-(1/2)*midpointBetaMap u) =
      2*s*(1-s)/(1+s)^3 := by
    change (2*s/(1+s))*(1-2*s/(1+s))*(1-(1/2)*(2*s/(1+s))) = _
    field_simp [hd.ne']
    ring
  have hRpos : 0 < 2*s*(1-s)/(1+s)^3 := by positivity
  have hrel : 1-u = (1-s)*(1+s) := by
    have h := sq_sqrt hu.1.le
    change s^2=u at h
    nlinarith only [h]
  change |1/(s*(1+s)^2)| * legendreCurveIntegrand (1/2) (midpointBetaMap u) = _
  rw [abs_of_nonneg (by positivity),legendreCurveIntegrand,hR]
  have hD : 0 ≤ midpointBetaDensity u :=
    mul_nonneg (rpow_nonneg hu.1.le _) (rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
  apply (pow_left_inj₀ (by positivity)
    (mul_nonneg (by positivity) hD) (by decide : (2:ℕ)≠0)).mp
  rw [mul_pow,mul_pow,div_pow,div_pow,div_pow,sq_sqrt hRpos.le,
    sq_sqrt (by norm_num : (0:ℝ)≤2),midpointBeta_density_square hu,one_pow]
  change _ = 1/2*(1/(s^3*(1-u)))
  rw [hrel]
  field_simp [hs.ne',hd.ne',(sub_pos.mpr hs₁).ne']

private theorem elliptic_midpoint_real_beta :
    π*hypergeometricF (1/2) = (1/sqrt 2) * (∫ u in Ioo (0:ℝ) 1, midpointBetaDensity u) := by
  rw [← legendreCurve_first_period (p:=1/2) (by norm_num) (by norm_num)]
  have h := integral_image_eq_integral_abs_deriv_smul
    (f:=midpointBetaMap) (f':=fun u => 1/(sqrt u*(1+sqrt u)^2))
    measurableSet_Ioo (fun u hu => (midpointBetaMap_hasDerivAt hu.1).hasDerivWithinAt)
    midpointBetaMap_injOn (legendreCurveIntegrand (1/2))
  rw [midpointBetaMap_image] at h
  rw [h,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo
    (fun _ hu => midpointBeta_change_integrand hu)

private theorem midpointBeta_density_gamma :
    (∫ u in Ioo (0:ℝ) 1, midpointBetaDensity u) =
      Gamma (1/4)*Gamma (1/2)/Gamma (3/4) := by
  have hG := Complex.betaIntegral_eq_Gamma_mul_div (1/4) (1/2)
    (by norm_num [Complex.div_re]) (by norm_num [Complex.div_re])
  rw [show (1/4:ℂ)+1/2=3/4 by norm_num] at hG
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc
    _ = Complex.betaIntegral (1/4) (1/2) := by
      rw [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      have hu' : 0 ≤ 1-u := sub_nonneg.mpr hu.2.le
      change ((u^(-(3/4):ℝ)*(1-u)^(-(1/2):ℝ):ℝ):ℂ) =
        (u:ℂ)^((1/4:ℂ)-1)*(1-(u:ℂ))^((1/2:ℂ)-1)
      rw [Complex.ofReal_mul,Complex.ofReal_cpow hu.1.le,Complex.ofReal_cpow hu',
        Complex.ofReal_sub,Complex.ofReal_one]
      norm_num
    _ = _ := by
      have h₁ : Complex.Gamma (1/4) = (Gamma (1/4):ℂ) := by
        rw [← show ((1/4:ℝ):ℂ) = (1/4:ℂ) by norm_num,Complex.Gamma_ofReal]
      have h₂ : Complex.Gamma (1/2) = (Gamma (1/2):ℂ) := by
        rw [← show ((1/2:ℝ):ℂ) = (1/2:ℂ) by norm_num,Complex.Gamma_ofReal]
      have h₃ : Complex.Gamma (3/4) = (Gamma (3/4):ℂ) := by
        rw [← show ((3/4:ℝ):ℂ) = (3/4:ℂ) by norm_num,Complex.Gamma_ofReal]
      rw [h₁,h₂,h₃] at hG
      simpa only [Complex.ofReal_div,Complex.ofReal_mul] using hG

theorem spatial_gamma_quarter_reflection :
    Gamma (1/4) * Gamma (3/4) = π*sqrt 2 := by
  have hs : (sqrt 2)^2=2 := sq_sqrt (by norm_num)
  have h := Gamma_mul_Gamma_one_sub (1/4)
  rw [show (1:ℝ)-1/4=3/4 by norm_num,show π*(1/4)=π/4 by ring,sin_pi_div_four] at h
  rw [h]
  apply (div_eq_iff (by positivity : sqrt 2/2≠0)).mpr
  calc
    π = π*((sqrt 2)^2/2) := by rw [hs]; ring
    _ = _ := by ring

theorem spatial_elliptic_midpoint :
    ellipticParameterK (1/2) = Gamma (1/4)^2/(4*sqrt π) := by
  have h := elliptic_midpoint_real_beta
  rw [midpointBeta_density_gamma,Real.Gamma_one_half_eq] at h
  have hs : (sqrt π)^2=π := sq_sqrt pi_pos.le
  have hs₂ : (sqrt 2)^2=2 := sq_sqrt (by norm_num)
  have h₃ : Gamma (3/4)≠0 := (Gamma_pos_of_pos (by norm_num : (0:ℝ)<3/4)).ne'
  have hp : sqrt π≠0 := (sqrt_pos.mpr pi_pos).ne'
  have h₂ : sqrt 2≠0 := (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hQ := spatial_gamma_quarter_reflection
  unfold ellipticParameterK
  have hk : π*hypergeometricF (1/2) =
      Gamma (1/4)*sqrt π/(sqrt 2*Gamma (3/4)) := by
    rw [h]
    field_simp [h₃,h₂]
  rw [show π/2*hypergeometricF (1/2) = (π*hypergeometricF (1/2))/2 by ring,hk,div_div]
  apply (div_eq_div_iff (by positivity : sqrt 2*Gamma (3/4)*2≠0)
    (by positivity : 4*sqrt π≠0)).mpr
  rw [show Gamma (1/4)*sqrt π*(4*sqrt π) = 4*Gamma (1/4)*(sqrt π)^2 by ring,
    hs,show Gamma (1/4)^2*(sqrt 2*Gamma (3/4)*2) =
      2*Gamma (1/4)*(Gamma (1/4)*Gamma (3/4))*sqrt 2 by ring,hQ,
    show 2*Gamma (1/4)*(π*sqrt 2)*sqrt 2 =
      2*π*Gamma (1/4)*(sqrt 2)^2 by ring,hs₂]
  ring

theorem spatial_hypergeometric_midpoint :
    hypergeometricF (1/2)^2 = π/Gamma (3/4)^4 := by
  have h := elliptic_midpoint_real_beta
  rw [midpointBeta_density_gamma,Real.Gamma_one_half_eq] at h
  have h₃ : Gamma (3/4)≠0 := (Gamma_pos_of_pos (by norm_num : (0:ℝ)<3/4)).ne'
  have h₂ : sqrt 2≠0 := (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hs : (sqrt π)^2=π := sq_sqrt pi_pos.le
  have hs₂ : (sqrt 2)^2=2 := sq_sqrt (by norm_num)
  have hSq := congrArg (fun x : ℝ => x^2) h
  simp only [mul_pow,div_pow,one_pow] at hSq
  rw [hs,hs₂] at hSq
  have hR := congrArg (fun x : ℝ => x^2) spatial_gamma_quarter_reflection
  rw [mul_pow,mul_pow,hs₂] at hR
  apply (eq_div_iff (pow_ne_zero _ h₃)).mpr
  field_simp [h₃] at hSq
  have hB : (2*π:ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hB
  linear_combination (Gamma (3/4)^2)*hSq+hR

end
end PersymmetricExtremals.Chains.SineContinuum
