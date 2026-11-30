import PersymmetricExtremals.Chains.SineContinuum.CuspQProducts
import PersymmetricExtremals.Chains.SineContinuum.CuspThetaProductRatios
import PersymmetricExtremals.Chains.SineContinuum.CuspTriangularSeries

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex
open scoped Real

noncomputable section

private theorem cuspThetaTwo_nome {z : ℂ} (hz : 0 < z.im) :
    cuspComplexThetaTwo z = 2*Complex.exp (π*I*z/4)*cuspTriangularPsi (cuspNome z) := by
  have h := cuspThetaTwo_nome_expansion (z:=z/2) (by rw [div_ofNat_im]; positivity)
  rw [show 2*(z/2)=z by ring,← cuspNome_double,show 2*(z/2)=z by ring,
    show (π:ℂ)*I*(z/2)/2=π*I*z/4 by ring] at h
  exact h

theorem cuspTriangularPsi_product {X : ℂ} (hX : ‖X‖ < 1) :
    cuspTriangularPsi X = cuspQMinus (X^2)*cuspQPlus X := by
  rcases eq_or_ne X 0 with rfl|h₀
  · unfold cuspTriangularPsi
    rw [tsum_eq_single 0]
    · simp [cuspQMinus,cuspQPlus]
    · intro n hn
      have hn' : 0 < n := Nat.pos_of_ne_zero hn
      have hh : 2 ≤ n*(n+1) := by nlinarith
      simp [show n*(n+1)/2 ≠ 0 by omega]
  let z := Function.Periodic.invQParam 1 X
  have hz : 0 < z.im := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hX h₀
  have hq : cuspNome z = X := by
    simpa only [Function.Periodic.qParam,cuspNome,ofReal_one,div_one] using
      Function.Periodic.qParam_right_inv one_ne_zero h₀
  have h := (cuspThetaTwo_nome hz).symm.trans (cuspThetaTwo_eta_ratio hz)
  rw [cuspEta_eq_QMinus,cuspEta_eq_QMinus,cuspNome_double,hq] at h
  have he : Complex.exp (π*I*(2*z)/12)^2 / Complex.exp (π*I*z/12) =
      Complex.exp (π*I*z/4) := by
    rw [← Complex.exp_nat_mul,← Complex.exp_sub]
    congr 1
    push_cast
    ring
  have hfac (a b c d : ℂ) : (2*a*b)/(c*d) = 2*(a/c)*(b/d) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [mul_pow,← mul_assoc (2:ℂ),hfac,he] at h
  have hc : 2*Complex.exp (π*I*z/4) ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have h := (mul_left_cancel₀ hc) (by simpa only [mul_assoc] using h)
  rw [h]
  apply (div_eq_iff (cuspQMinus_nonzero hX)).mpr
  rw [cuspQMinus_sq hX]
  ring

theorem cuspTriangularPsi_product_explicit {X : ℂ} (hX : ‖X‖ < 1) :
    cuspTriangularPsi X = ∏' n : ℕ, (1-X^(2*(n+1)))*(1+X^(n+1)) := by
  rw [cuspTriangularPsi_product hX]
  have hX₂ : ‖X^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hX (by decide)
  have h := (cuspQMinus_multipliable hX₂).tprod_mul (cuspQPlus_multipliable hX)
  simpa only [cuspQMinus,cuspQPlus,pow_mul] using h.symm

private theorem cuspExp_imaginary (a r : ℝ) :
    Complex.exp ((a:ℂ)*I*cuspImaginary r) = (Real.exp (-a*r):ℂ) := by
  rw [cuspImaginary,Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((a:ℂ)*(r:ℂ))*I_sq

/-- The positive nome (Q=e^{-pi r}) of the theta constants. -/
def cuspRealThetaNome (r : ℝ) : ℂ := (Real.exp (-π*r):ℂ)

private theorem cuspRealThetaNome_norm_lt_one {r : ℝ} (hr : 0 < r) :
    ‖cuspRealThetaNome r‖ < 1 := by
  rw [cuspRealThetaNome,norm_real,Real.norm_eq_abs,Real.abs_exp,Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hr

private theorem cuspRealThetaNome_double (r : ℝ) :
    cuspRealThetaNome (2*r) = cuspRealThetaNome r^2 := by
  rw [cuspRealThetaNome,cuspRealThetaNome,← ofReal_pow,← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

private theorem cuspNome_imaginary_eq_square (r : ℝ) :
    cuspNome (cuspImaginary r) = cuspRealThetaNome r^2 := by
  unfold cuspNome cuspRealThetaNome
  rw [show (2:ℂ)*π=((2*π:ℝ):ℂ) by push_cast; ring,cuspExp_imaginary,
    ← ofReal_pow,← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

private theorem cuspEta_imaginary_QMinus (r : ℝ) :
    (cuspEtaAxis r:ℂ) =
      (Real.exp (-π*r/12):ℂ)*cuspQMinus (cuspRealThetaNome r^2) := by
  rw [← cuspEta_imaginary,cuspEta_eq_QMinus,cuspNome_imaginary_eq_square]
  rw [show (π:ℂ)*I*cuspImaginary r/12 = ((π/12:ℝ):ℂ)*I*cuspImaginary r by push_cast; ring,
    cuspExp_imaginary]
  congr 2
  ring

theorem cuspThetaTwo_Q_product {r : ℝ} (hr : 0 < r) :
    (thetaTwo r:ℂ) =
      2*(Real.exp (-π*r/4):ℂ)*cuspQMinus (cuspRealThetaNome r^2)*
        cuspQPlus (cuspRealThetaNome r^2)^2 := by
  have hN : ‖cuspRealThetaNome r^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (cuspRealThetaNome_norm_lt_one hr) (by decide)
  rw [← (cuspComplexTheta_imaginary r).1,
    cuspThetaTwo_nome (by rwa [cuspImaginary_im]),cuspNome_imaginary_eq_square,
    cuspTriangularPsi_product hN,cuspQMinus_sq hN,
    show (π:ℂ)*I*cuspImaginary r/4 = ((π/4:ℝ):ℂ)*I*cuspImaginary r by push_cast; ring,
    cuspExp_imaginary,show -(π/4)*r= -π*r/4 by ring]
  ring

theorem cuspThetaFour_Q_product {r : ℝ} (hr : 0 < r) :
    (thetaFour r:ℂ) = cuspQMinus (cuspRealThetaNome r^2)*cuspQOddMinus (cuspRealThetaNome r)^2 := by
  have h := congrArg Complex.ofReal (cuspThetaFour_etaAxis_ratio hr)
  simp only [ofReal_div,ofReal_pow] at h
  rw [cuspEta_imaginary_QMinus,cuspEta_imaginary_QMinus,
    ← cuspRealThetaNome_double,show 2*(r/2)=r by ring] at h
  have hn := cuspQMinus_nonzero (q:=cuspRealThetaNome r^2) (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (cuspRealThetaNome_norm_lt_one hr) (by decide))
  rw [mul_pow,mul_div_mul_comm,← ofReal_pow,← Real.exp_nat_mul,
    show (2:ℕ)*( -π*(r/2)/12) = -π*r/12 by norm_num; ring,
    div_self (ofReal_ne_zero.mpr (Real.exp_ne_zero _)),one_mul,
    ← cuspQMinus_even_odd (cuspRealThetaNome_norm_lt_one hr)] at h
  rw [h]
  apply (div_eq_iff hn).mpr
  ring

theorem cuspThetaThree_Q_product {r : ℝ} (hr : 0 < r) :
    (thetaThree r:ℂ) = cuspQMinus (cuspRealThetaNome r^2)*cuspQOddPlus (cuspRealThetaNome r)^2 := by
  have h := congrArg Complex.ofReal (thetaThree_mul_thetaFour hr)
  simp only [ofReal_mul,ofReal_pow] at h
  have hr₂ : 0 < 2*r := by positivity
  rw [cuspThetaFour_Q_product hr₂,cuspRealThetaNome_double] at h
  have hq₂ : ‖cuspRealThetaNome r^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (cuspRealThetaNome_norm_lt_one hr) (by decide)
  rw [show cuspQMinus ((cuspRealThetaNome r^2)^2)*cuspQOddMinus (cuspRealThetaNome r^2)^2 =
    (cuspQMinus ((cuspRealThetaNome r^2)^2)*cuspQOddMinus (cuspRealThetaNome r^2))*
      cuspQOddMinus (cuspRealThetaNome r^2) by ring,
    cuspQMinus_even_odd hq₂] at h
  have hn : (thetaFour r:ℂ) ≠ 0 := ofReal_ne_zero.mpr (thetaFour_positive hr).ne'
  apply mul_right_cancel₀ hn
  rw [h, cuspThetaFour_Q_product hr, cuspQOddMinus_sq (cuspRealThetaNome_norm_lt_one hr)]
  ring

theorem cuspThetaTwoFour_Q_product {r : ℝ} (hr : 0 < r) :
    ((thetaTwo r*thetaFour r:ℝ):ℂ) =
      2*(Real.exp (-π*r/4):ℂ)*cuspTriangularPsi (-cuspRealThetaNome r)^2 := by
  have hq := cuspRealThetaNome_norm_lt_one hr
  rw [ofReal_mul,cuspThetaTwo_Q_product hr,cuspThetaFour_Q_product hr,
    cuspTriangularPsi_product (by simpa only [norm_neg] using hq),
    neg_sq,cuspQPlus_neg hq]
  ring

theorem cuspThetaEta_Q_product {r : ℝ} (hr : 0 < r) :
    ((thetaTwo r*thetaThree r*thetaFour r:ℝ):ℂ) =
      2*(Real.exp (-π*r/4):ℂ)*cuspQMinus (cuspRealThetaNome r^2)^3 := by
  rw [cuspThetaEtaProduct hr,ofReal_mul,ofReal_ofNat,ofReal_pow,cuspEta_imaginary_QMinus,
    mul_pow,← ofReal_pow,← Real.exp_nat_mul,
    show (3:ℕ)*(-π*r/12)=-π*r/4 by norm_num; ring]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
