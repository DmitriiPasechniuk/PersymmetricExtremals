import PersymmetricExtremals.Chains.SineContinuum.CuspThetaSplit

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex
open scoped Real

noncomputable section

/-- The printed generating function of triangular numbers. -/
def cuspTriangularPsi (X : ℂ) : ℂ := ∑' k : ℕ, X^(k*(k+1)/2)

theorem cuspThetaTwo_nome_expansion {z : ℂ} (hz : 0 < z.im) :
    cuspComplexThetaTwo (2*z) =
      2*Complex.exp (π*I*z/2)*cuspTriangularPsi (cuspNome z^2) := by
  have hz₂ : 0 < (2*z).im := by simp [Complex.mul_im]; positivity
  have h := (hasSum_jacobiTheta₂_term z hz₂).nat_add_neg_add_one
  have h₁ : HasSum (fun n : ℕ => 2*(cuspNome z^2)^(n*(n+1)/2)) (jacobiTheta₂ z (2*z)) := by
    refine h.congr_fun fun n => ?_
    have he : 2*(n*(n+1)/2)=n*(n+1) := by
      obtain ⟨k,hk⟩ := Nat.even_mul_succ_self n
      omega
    rw [← pow_mul,he,cuspNome,← Complex.exp_nat_mul]
    simp only [jacobiTheta₂_term]
    have hP : ((n*(n+1):ℕ):ℂ)*(2*π*I*z) =
        2*π*I*(n:ℂ)*z+π*I*(n:ℂ)^2*(2*z) := by push_cast; ring
    rw [hP]
    change 2*Complex.exp (2*π*I*(n:ℂ)*z+π*I*(n:ℂ)^2*(2*z)) =
      Complex.exp (2*π*I*(n:ℂ)*z+π*I*(n:ℂ)^2*(2*z)) +
        Complex.exp (2*π*I*((-((n:ℤ)+1):ℤ):ℂ)*z+π*I*((-((n:ℤ)+1):ℤ):ℂ)^2*(2*z))
    rw [show (2:ℂ)*π*I*((-((n:ℤ)+1):ℤ):ℂ)*z+π*I*((-((n:ℤ)+1):ℤ):ℂ)^2*(2*z) =
        2*π*I*(n:ℂ)*z+π*I*(n:ℂ)^2*(2*z) by push_cast; ring]
    ring
  have hJ : jacobiTheta₂ z (2*z) = 2*cuspTriangularPsi (cuspNome z^2) := by
    rw [← h₁.tsum_eq,tsum_mul_left,cuspTriangularPsi]
  rw [cuspComplexThetaTwo,show 2*z/2=z by ring,hJ,
    show (π:ℂ)*I*(2*z)/4=π*I*z/2 by ring]
  ring

private theorem cuspThetaTwo_twelfth_nome {z : ℂ} (hz : 0 < z.im) :
    cuspComplexThetaTwo (2*z)^12/16 = 256*cuspNome z^3*cuspTriangularPsi (cuspNome z^2)^12 := by
  rw [cuspThetaTwo_nome_expansion hz]
  have h : Complex.exp (π*I*z/2)^12 = cuspNome z^3 := by
    rw [cuspNome,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [mul_pow,h]
  ring

theorem cuspTriangularPsi_twelfth {X : ℂ} (hX : ‖X‖ < 1) :
    HasSum (fun k : ℕ => ((sigmaFive (2*k+1):ℂ)-cuspCoefficient (2*k+1))*X^(2*k+1))
      (256*X^3*cuspTriangularPsi (X^2)^12) := by
  rcases eq_or_ne X 0 with rfl|h₀
  · simp [zero_pow]
  let z := Function.Periodic.invQParam 1 X
  have hz : 0 < z.im := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hX h₀
  have hq : cuspNome z = X := by
    simpa only [Function.Periodic.qParam,cuspNome,ofReal_one,div_one] using
      Function.Periodic.qParam_right_inv one_ne_zero h₀
  have h := cuspThetaOddDivisors hz
  have hG := cuspG_hasSum hz
  let f (k : ℕ) := 2*k+1
  have hf : Function.Injective f := by intro a b h; dsimp only [f] at h; omega
  have hOdd := (hf.hasSum_iff (f := fun n => (oddSigmaFive n:ℂ)*cuspNome z^n) (fun n hn => by
    have he : Even n := by
      by_contra! hne
      obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hne
      exact hn ⟨k,by dsimp only [f]; omega⟩
    simp only [oddSigmaFive_of_even he,Nat.cast_zero,zero_mul])).mpr h
  rw [cuspThetaTwo_twelfth_nome hz,hq] at hOdd
  rw [hq] at hG
  have hh := hOdd.sub hG
  rw [add_sub_cancel_right] at hh
  refine hh.congr_fun fun k => ?_
  dsimp only [f,Function.comp_apply,Pi.sub_apply]
  rw [oddSigmaFive_of_odd (by exact ⟨k,by omega⟩)]
  unfold sigmaFive
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
