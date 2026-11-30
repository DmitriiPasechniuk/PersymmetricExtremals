import PersymmetricExtremals.Chains.SineContinuum.CuspAxisIdentity
import PersymmetricExtremals.Chains.SineContinuum.CuspEisensteinOdd
import PersymmetricExtremals.Chains.SineContinuum.CuspThetaEisensteinAxis
import PersymmetricExtremals.Chains.SineContinuum.CuspThetaEtaAxis
import PersymmetricExtremals.Chains.SineContinuum.CuspThetaMellin

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter Set
open UpperHalfPlane hiding I
open scoped Real

noncomputable section

private theorem cuspImaginary_scale (k v : ℝ) :
    cuspImaginary (k*v) = (k:ℂ)*cuspImaginary v := by
  unfold cuspImaginary
  push_cast
  ring

private theorem re_four_scale_im {z : ℂ} (hz : 0 < z.im) (k : ℝ) (hk : 0 < k) :
    0 < ((k:ℂ)*z).im := by
  simp only [Complex.mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
  positivity

theorem cuspComplexThetaTwo_duplication {z : ℂ} (hz : 0 < z.im) :
    cuspComplexThetaTwo z^2 = 2*cuspComplexThetaThree (2*z)*cuspComplexThetaTwo (2*z) := by
  have hh (w : ℂ) (hw : 0 < w.im) :
      DifferentiableAt ℂ (fun u => 2*cuspComplexThetaThree (2*u)*cuspComplexThetaTwo (2*u)) w := by
    have hw₂ := re_four_scale_im hw 2 (by norm_num)
    have h₂ : DifferentiableAt ℂ (fun u => cuspComplexThetaTwo (2*u)) w :=
      (cuspComplexTheta_differentiableAt hw₂).1.comp w (by fun_prop)
    have h₃ : DifferentiableAt ℂ (fun u => cuspComplexThetaThree (2*u)) w :=
      (cuspComplexTheta_differentiableAt hw₂).2.1.comp w (by fun_prop)
    fun_prop
  apply cuspHalfPlane_eqOn_of_imaginary
    (f := fun u => cuspComplexThetaTwo u^2)
    (g := fun u => 2*cuspComplexThetaThree (2*u)*cuspComplexThetaTwo (2*u))
    (fun u hu => (cuspComplexTheta_differentiableAt hu).1.pow 2) hh _ hz
  intro r hr
  rw [← show cuspImaginary (2*r) = 2*cuspImaginary r from cuspImaginary_scale 2 r,
    (cuspComplexTheta_imaginary r).1, (cuspComplexTheta_imaginary (2*r)).1,
    (cuspComplexTheta_imaginary (2*r)).2.1]
  exact_mod_cast thetaTwo_duplication hr

private theorem cuspThetaTriangularCombination {z : ℂ} (hz : 0 < z.im) :
    (-cuspThetaEisenstein z + 33*cuspThetaEisenstein (2*z) -
      32*cuspThetaEisenstein (4*z))/504 = cuspComplexThetaTwo (2*z)^12/16+cuspG z := by
  let F (z : ℂ) := (-cuspThetaEisenstein z + 33*cuspThetaEisenstein (2*z) -
      32*cuspThetaEisenstein (4*z))/504
  let G (z : ℂ) := cuspComplexThetaTwo (2*z)^12/16+cuspG z
  have hF (w : ℂ) (hw : 0 < w.im) : DifferentiableAt ℂ F w := by
    have h₁ := cuspThetaEisenstein_holo hw
    have h₂ : DifferentiableAt ℂ (fun z : ℂ => cuspThetaEisenstein (2*z)) w :=
      (cuspThetaEisenstein_holo (re_four_scale_im hw 2 (by norm_num))).comp w (by fun_prop)
    have h₄ : DifferentiableAt ℂ (fun z : ℂ => cuspThetaEisenstein (4*z)) w :=
      (cuspThetaEisenstein_holo (re_four_scale_im hw 4 (by norm_num))).comp w (by fun_prop)
    unfold F
    fun_prop
  have hG (w : ℂ) (hw : 0 < w.im) : DifferentiableAt ℂ G w := by
    have h₂ : DifferentiableAt ℂ (fun u => cuspComplexThetaTwo (2*u)) w :=
      (cuspComplexTheta_differentiableAt (re_four_scale_im hw 2 (by norm_num))).1.comp w (by fun_prop)
    have h := cuspG_differentiableAt hw
    unfold G
    fun_prop
  apply cuspHalfPlane_eqOn_of_imaginary hF hG ?_ hz
  intro v hv
  have hv₂ : 0 < 2*v := by positivity
  have h := cuspThetaE6Axis_triangular_combination hv₂
  have hx := cuspThetaEtaFourths hv₂
  rw [show 2*v/2=v by ring] at h hx
  have hc : ((((thetaTwo (2*v)^4)^3/16) : ℝ):ℂ) +
      ((thetaTwo (2*v)^4*thetaFour (2*v)^4*thetaThree (2*v)^4 : ℝ):ℂ)/16 =
      (thetaTwo (2*v):ℂ)^12/16+cuspG (cuspImaginary v) := by
    rw [mul_right_comm (thetaTwo (2*v)^4),hx]
    push_cast
    ring
  unfold F G
  rw [← cuspThetaEisenstein_imaginary,
    ← show cuspImaginary (2*v)=2*cuspImaginary v from cuspImaginary_scale 2 v,
    ← show cuspImaginary (4*v)=4*cuspImaginary v from cuspImaginary_scale 4 v,
    ← cuspThetaEisenstein_imaginary, ← cuspThetaEisenstein_imaginary,
    show 4*v=2*(2*v) by ring, (cuspComplexTheta_imaginary (2*v)).1]
  exact (by exact_mod_cast h : _ = _).trans hc

private theorem cuspNome_scale_nat (k : ℕ) (z : ℂ) :
    cuspNome ((k:ℂ)*z) = (cuspNome z)^k := by
  rw [cuspNome,cuspNome,← Complex.exp_nat_mul]
  congr 1
  ring

theorem cuspThetaEisenstein_qExpansion {z : ℂ} (hz : 0 < z.im) :
    cuspThetaEisenstein z = 1-504*cuspSigmaFiveSeries (cuspNome z) := by
  let w : ℍ := ⟨z,hz⟩
  have h := EisensteinSeries.q_expansion_bernoulli
    (show 3 ≤ (6:ℕ) by decide) (by decide : Even (6:ℕ)) w
  rw [show bernoulli 6 = 1/42 by decide +kernel] at h
  norm_num at h
  rw [cuspThetaEisenstein_eq_E6 w,h]
  congr 2
  change (∑' n : ℕ+, (sigmaFive n:ℂ)*cuspNome z^(n:ℕ)) = cuspSigmaFiveSeries (cuspNome z)
  rw [tsum_pnat_eq_tsum_succ (f := fun n => (sigmaFive n:ℂ)*cuspNome z^n)]
  have hs := (cuspSigmaFiveSeries_hasSum (cuspNome_norm_lt_one hz)).summable.tsum_eq_zero_add
  rw [cuspSigmaFiveSeries,hs]
  simp [sigmaFive]


theorem cuspThetaOddDivisors {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n => (oddSigmaFive n:ℂ)*cuspNome z^n)
      (cuspComplexThetaTwo (2*z)^12/16+cuspG z) := by
  have h := cuspSigmaFiveSeries_oddCombination (cuspNome_norm_lt_one hz)
  rw [← cuspThetaTriangularCombination hz]
  convert h using 1
  have hz₂ : 0 < (2*z).im := by
    simpa only [ofReal_ofNat] using re_four_scale_im hz 2 (by norm_num)
  have hz₄ : 0 < (4*z).im := by
    simpa only [ofReal_ofNat] using re_four_scale_im hz 4 (by norm_num)
  have hN₂ : cuspNome (2*z) = cuspNome z^2 := by simpa using cuspNome_scale_nat 2 z
  have hN₄ : cuspNome (4*z) = cuspNome z^4 := by simpa using cuspNome_scale_nat 4 z
  rw [cuspThetaEisenstein_qExpansion hz,cuspThetaEisenstein_qExpansion hz₂,
    cuspThetaEisenstein_qExpansion hz₄,hN₂,hN₄]
  ring

private theorem cuspTheta_shifted_two {r : ℝ} (hr : 0 < r) :
    cuspComplexThetaTwo (2*(1/4+cuspImaginary (r/4)))^12/16 =
      -I*(cuspThetaEnergyCore r : ℂ) := by
  let z : ℂ := 2*(1/4+cuspImaginary (r/4))
  have hz : 0 < z.im := by
    dsimp [z]
    simp [Complex.mul_im]
    positivity
  have h := cuspComplexThetaTwo_duplication hz
  have hZ : 2*z = cuspImaginary r+1 := by
    dsimp [z]
    rw [cuspImaginary, cuspImaginary, ofReal_div, ofReal_ofNat]
    ring
  rw [hZ,(cuspComplexTheta_translate _).1,(cuspComplexTheta_translate _).2.1] at h
  obtain ⟨h₂,h₃,h₄⟩ := cuspComplexTheta_imaginary r
  rw [h₂,h₄] at h
  have he : Complex.exp (π*I/4)^6 = -I := by
    rw [← Complex.exp_nat_mul,
      show ((6:ℕ):ℂ)*(π*I/4)=π*I+π/2*I by push_cast; ring,
      Complex.exp_add,exp_pi_mul_I,exp_pi_div_two_mul_I,neg_one_mul]
  change cuspComplexThetaTwo z^12/16 = _
  rw [show cuspComplexThetaTwo z^12 = (cuspComplexThetaTwo z^2)^6 by ring,
    h]
  simp only [mul_pow,he,cuspThetaEnergyCore,ofReal_mul,ofReal_pow,ofReal_ofNat]
  ring

theorem cuspThetaEisenstein_split {r : ℝ} (hr : 0 < r) :
    (cuspThetaEnergyCore r : ℂ) =
      cuspTwist (cuspImaginary (r/4))-cuspEisensteinAxis r := by
  let z := 1/4+cuspImaginary (r/4)
  have hz : 0 < z.im := by dsimp [z]; simp; positivity
  have h := cuspThetaOddDivisors hz
  have hQ : cuspNome z = I*(Real.exp (-π*r/2) : ℂ) := by
    dsimp only [z]
    rw [add_comm,cuspNome_add_quarter,cuspNome,cuspImaginary,Complex.ofReal_exp]
    congr 2
    push_cast
    linear_combination ((π:ℂ)*(r:ℂ)/2)*I_sq
  have hr₄ : 0 < (cuspImaginary (r/4)).im := by simp; positivity
  have hG : cuspG z = I*cuspTwist (cuspImaginary (r/4)) := by
    dsimp only [z]
    rw [add_comm]
    exact cuspG_add_quarter hr₄
  have hθ := cuspTheta_shifted_two hr
  change cuspComplexThetaTwo (2*z)^12/16 = _ at hθ
  rw [hθ,hG,hQ] at h
  have hS := (cuspEisensteinAxis_hasSum hr).mul_left I
  have hEq : HasSum (fun n : ℕ => (oddSigmaFive n:ℂ)*
    (I*(Real.exp (-π*r/2):ℂ))^n) (I*cuspEisensteinAxis r) := by
    refine hS.congr_fun fun n => ?_
    rcases Nat.even_or_odd n with heven|hodd
    · have hχ : cuspCharacter n = 0 := by
        obtain ⟨k,hk⟩ := heven
        have hn : n = 2*k := by omega
        rw [cuspCharacter_sin,hn,Nat.cast_mul,Nat.cast_ofNat,
          show π*(2*(k:ℝ))/2 = k*π by ring, Real.sin_nat_mul_pi,ofReal_zero]
      simp only [oddSigmaFive_of_even heven,cuspEisensteinCoefficient,hχ,Nat.cast_zero,zero_mul,mul_zero]
    · rw [oddSigmaFive_of_odd hodd,cuspEisensteinCoefficient,mul_pow,
      cuspCharacter_I_pow_odd hodd,← ofReal_pow,← Real.exp_nat_mul,
      show (n:ℝ)*(-π*r/2) = -(π*(n:ℝ)/2)*r by ring]
      ring
  have ht := h.unique hEq
  have hI : I*(cuspTwist (cuspImaginary (r/4))-(cuspThetaEnergyCore r:ℂ)) =
      I*cuspEisensteinAxis r := by linear_combination ht
  have h' := mul_left_cancel₀ I_ne_zero hI
  linear_combination -h'

end
end PersymmetricExtremals.Chains.SineContinuum
