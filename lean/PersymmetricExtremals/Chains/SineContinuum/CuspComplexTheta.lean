import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import PersymmetricExtremals.Chains.SineContinuum.ThetaFour
import PersymmetricExtremals.Chains.SineContinuum.CuspFormFricke

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex
open scoped Real

noncomputable section

def cuspComplexThetaTwo (z : ℂ) : ℂ :=
  Complex.exp (π*I*z/4) * jacobiTheta₂ (z/2) z

def cuspComplexThetaThree (z : ℂ) : ℂ :=
  jacobiTheta₂ 0 z

def cuspComplexThetaFour (z : ℂ) : ℂ :=
  jacobiTheta₂ (1/2) z

theorem cuspComplexThetaTwo_series (z : ℂ) :
    cuspComplexThetaTwo z = ∑' n : ℤ, Complex.exp (π*I*((n:ℂ)+1/2)^2*z) := by
  rw [cuspComplexThetaTwo, jacobiTheta₂, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

theorem cuspComplexThetaThree_series (z : ℂ) :
    cuspComplexThetaThree z = ∑' n : ℤ, Complex.exp (π*I*(n:ℂ)^2*z) := by
  simp only [cuspComplexThetaThree, jacobiTheta₂, jacobiTheta₂_term, mul_zero, zero_add]

theorem cuspComplexThetaFour_series (z : ℂ) :
    cuspComplexThetaFour z = ∑' n : ℤ, (-1:ℂ)^n * Complex.exp (π*I*(n:ℂ)^2*z) := by
  unfold cuspComplexThetaFour jacobiTheta₂
  apply tsum_congr
  intro n
  rw [jacobiTheta₂_term, Complex.exp_add,
    show 2*(π:ℂ)*I*n*(1/2) = (n:ℂ)*((π:ℂ)*I) by ring,
    Complex.exp_int_mul, exp_pi_mul_I]

theorem cuspComplexTheta_imaginary (v : ℝ) :
    cuspComplexThetaTwo (cuspImaginary v) = thetaTwo v ∧
    cuspComplexThetaThree (cuspImaginary v) = thetaThree v ∧
    cuspComplexThetaFour (cuspImaginary v) = thetaFour v := by
  rw [cuspComplexThetaTwo_series, cuspComplexThetaThree_series, cuspComplexThetaFour_series,
    thetaTwo, thetaThree, gaussianTheta, gaussianTheta, thetaFour]
  have hExp (a : ℝ) (n : ℤ) :
      Complex.exp (π*I*((n:ℂ)+(a:ℂ))^2*cuspImaginary v) =
        (gaussianThetaTerm a v n : ℂ) := by
    rw [gaussianThetaTerm, Complex.ofReal_exp, cuspImaginary]
    congr 1
    push_cast
    linear_combination ((π:ℂ)*((n:ℂ)+(a:ℂ))^2*(v:ℂ))*I_sq
  constructor
  · rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using hExp (1/2) n
  constructor
  · rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simpa only [ofReal_zero, add_zero] using hExp 0 n
  · rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [thetaFourTerm, ofReal_mul, ofReal_zpow, ofReal_neg, ofReal_one]
    congr 1
    simpa only [ofReal_zero, add_zero] using hExp 0 n

private theorem cuspComplexTheta_two_differentiableAt {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ cuspComplexThetaTwo z := by
  unfold cuspComplexThetaTwo
  apply DifferentiableAt.mul (by fun_prop)
  have hd := (hasFDerivAt_jacobiTheta₂ (z/2) hz).differentiableAt
  change DifferentiableAt ℂ (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) (z/2,z) at hd
  apply DifferentiableAt.comp (f := fun w : ℂ => (w/2,w)) z hd
  fun_prop

theorem cuspComplexTheta_differentiableAt {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ cuspComplexThetaTwo z ∧
    DifferentiableAt ℂ cuspComplexThetaThree z ∧
    DifferentiableAt ℂ cuspComplexThetaFour z :=
  ⟨cuspComplexTheta_two_differentiableAt hz, differentiableAt_jacobiTheta₂_snd 0 hz,
    differentiableAt_jacobiTheta₂_snd (1/2) hz⟩

private theorem exp_int_square_eq_linear (n : ℤ) :
    Complex.exp (π*I*(n:ℂ)^2) = (-1:ℂ)^n := by
  obtain ⟨k,hk⟩ := Int.even_mul_succ_self (n-1)
  have h : (n:ℂ)^2 = (n:ℂ) + 2*(k:ℂ) := by exact_mod_cast (show n^2 = n+2*k by nlinarith)
  rw [h, mul_add, Complex.exp_add,
    show (π:ℂ)*I*(2*(k:ℂ)) = (k:ℂ)*(2*π*I) by ring,
    exp_int_mul_two_pi_mul_I, mul_one,
    show (π:ℂ)*I*(n:ℂ) = (n:ℂ)*((π:ℂ)*I) by ring, Complex.exp_int_mul, exp_pi_mul_I]

private theorem exp_int_successor_product (n : ℤ) :
    Complex.exp (π*I*((n:ℂ)^2+(n:ℂ))) = 1 := by
  obtain ⟨k,hk⟩ := Int.even_mul_succ_self n
  have h : (n:ℂ)^2+(n:ℂ) = 2*(k:ℂ) := by exact_mod_cast (show n^2+n = 2*k by nlinarith)
  rw [h, show (π:ℂ)*I*(2*(k:ℂ)) = (k:ℂ)*(2*π*I) by ring,
    exp_int_mul_two_pi_mul_I]

theorem cuspComplexTheta_translate (z : ℂ) :
    cuspComplexThetaTwo (z+1) = Complex.exp (π*I/4)*cuspComplexThetaTwo z ∧
    cuspComplexThetaThree (z+1) = cuspComplexThetaFour z ∧
    cuspComplexThetaFour (z+1) = cuspComplexThetaThree z := by
  constructor
  · rw [cuspComplexThetaTwo_series, cuspComplexThetaTwo_series, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [show (π:ℂ)*I*((n:ℂ)+1/2)^2*(z+1) =
      π*I/4 + (π*I*((n:ℂ)^2+n) + π*I*((n:ℂ)+1/2)^2*z) by ring,
      Complex.exp_add, Complex.exp_add, exp_int_successor_product, one_mul]
  constructor
  · rw [cuspComplexThetaThree_series, cuspComplexThetaFour_series]
    apply tsum_congr
    intro n
    rw [mul_add, mul_one, add_comm, Complex.exp_add, exp_int_square_eq_linear]
  · rw [cuspComplexThetaFour_series, cuspComplexThetaThree_series]
    apply tsum_congr
    intro n
    rw [mul_add, mul_one, add_comm, Complex.exp_add, exp_int_square_eq_linear,
      ← mul_assoc, ← zpow_add₀ (by norm_num : (-1:ℂ)≠0)]
    rw [← two_mul, zpow_mul, zpow_ofNat, neg_one_sq, one_zpow, one_mul]

theorem cuspComplexTheta_invert {z : ℂ} (hz : 0 < z.im) :
    let J := (-I*z) ^ (1/2:ℂ)
    cuspComplexThetaTwo (-1/z) = J*cuspComplexThetaFour z ∧
    cuspComplexThetaThree (-1/z) = J*cuspComplexThetaThree z ∧
    cuspComplexThetaFour (-1/z) = J*cuspComplexThetaTwo z := by
  let J := (-I*z) ^ (1/2:ℂ)
  have hz₀ : z ≠ 0 := by intro h; rw [h, zero_im] at hz; exact lt_irrefl 0 hz
  have hI : I ≠ 0 := I_ne_zero
  have hJ : J ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr hI) hz₀))
  have H (w : ℂ) :
      jacobiTheta₂ (w/z) (-1/z) = J * Complex.exp (π*I*w^2/z) * jacobiTheta₂ w z := by
    have he := jacobiTheta₂_functional_equation w z
    change jacobiTheta₂ w z = 1/J*Complex.exp (-π*I*w^2/z)*_ at he
    rw [he, show -π*I*w^2/z = -(π*I*w^2/z) by ring, Complex.exp_neg]
    field_simp [hJ, Complex.exp_ne_zero]
  refine ⟨?_, ?_, ?_⟩
  · have h₁ := H (1/2)
    have ha : (1/2:ℂ)/z = -((-1/z)/2) := by ring
    rw [ha, jacobiTheta₂_neg_left] at h₁
    rw [cuspComplexThetaTwo, h₁, cuspComplexThetaFour]
    rw [show (π:ℂ)*I*(-1/z)/4 = -(π*I*(1/2:ℂ)^2/z) by ring, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
    have hJ' : (-(I*z))^(1/2:ℂ) = J := by
      simp only [J, neg_mul]
    rw [hJ']
    exact mul_comm _ _
  · simpa only [zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero, Complex.exp_zero, mul_one,
      cuspComplexThetaThree] using H 0
  · have h₂ := H (z/2)
    rw [show z/2/z = (1/2:ℂ) by field_simp, show (π:ℂ)*I*(z/2)^2/z = π*I*z/4 by field_simp; ring]
      at h₂
    simpa only [cuspComplexThetaFour, cuspComplexThetaTwo, mul_assoc] using h₂

end
end PersymmetricExtremals.Chains.SineContinuum
