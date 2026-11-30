import PersymmetricExtremals.Chains.SineContinuum.CuspThetaEtaAxis
import PersymmetricExtremals.Chains.SineContinuum.ThetaIntegrals
import PersymmetricExtremals.Chains.SineContinuum.CuspMellin

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex MeasureTheory Set
open scoped Real Interval

noncomputable section

theorem cuspEllipticMoment_unweighted_eta :
    ((∫ p in (0:ℝ)..1, ellipticParameterK p^3*ellipticParameterK (1-p) : ℝ):ℂ) =
      (π:ℂ)^5 * (∫ r in Ioi (0:ℝ), (r:ℂ)*cuspG (cuspImaginary (r/2))) := by
  have h := ellipticMoment_eq_thetaIntegral (a:=0) (by norm_num)
  simp only [pow_zero,one_mul] at h
  rw [h,ofReal_mul,ofReal_div,ofReal_pow,ofReal_ofNat,← integral_complex_ofReal,
    ← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [thetaMomentAt, Nat.mul_zero,add_zero,ofReal_mul,ofReal_pow]
  have ht := cuspThetaEtaFourths hr
  simp only [ofReal_mul,ofReal_pow] at ht
  rw [show (r:ℂ)*(thetaTwo r:ℂ)^4*(thetaThree r:ℂ)^4*(thetaFour r:ℂ)^4 =
       (r:ℂ)*((thetaTwo r:ℂ)^4*(thetaThree r:ℂ)^4*(thetaFour r:ℂ)^4) by ring, ht]
  ring

theorem cuspEllipticMoment_unweighted_scale :
    (∫ r in Ioi (0:ℝ), (r:ℂ)*cuspG (cuspImaginary (r/2))) = 4*cuspM 2 := by
  have h := mellin_comp_mul_left (cuspG ∘ cuspImaginary) (2:ℂ)
    (show 0 < (1/2:ℝ) by norm_num)
  rw [mellin, show (2:ℂ)-1=1 by norm_num] at h
  simp only [cpow_one,smul_eq_mul,Function.comp_apply] at h
  have ha : (((1/2:ℝ):ℂ)^(-(2:ℂ))) = 4 := by
    rw [cpow_neg,cpow_ofNat]
    norm_num
  rw [ha] at h
  simpa only [cuspM, show ∀ r : ℝ, (1/2)*r = r/2 by intro r; ring] using h

theorem cuspEllipticMoment_unweighted_L :
    ((∫ p in (0:ℝ)..1, ellipticParameterK p^3*ellipticParameterK (1-p) : ℝ):ℂ) =
      (π:ℂ)^3*cuspL 2 := by
  have hΓ : Gamma 2 = 1 := by simp
  rw [cuspEllipticMoment_unweighted_eta, cuspEllipticMoment_unweighted_scale, cuspL,
    hΓ, cpow_ofNat, div_one]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
