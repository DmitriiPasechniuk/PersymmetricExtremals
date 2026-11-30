import PersymmetricExtremals.Chains.SineContinuum.CuspThetaOneNormalized
import PersymmetricExtremals.Chains.SineContinuum.CuspThetaEtaAxis
import PersymmetricExtremals.Chains.SineContinuum.CuspAxisIdentity

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter Set ModularForm
open UpperHalfPlane hiding I
open scoped Real Topology Modular MatrixGroups

noncomputable section

private def cuspComplexThetaProduct (τ : ℂ) : ℂ :=
  cuspComplexThetaTwo τ*cuspComplexThetaThree τ*cuspComplexThetaFour τ

private theorem cuspComplexThetaProduct_nonzero {τ : ℂ} (hτ : 0 < τ.im) :
    cuspComplexThetaProduct τ ≠ 0 := by
  let w : ℍ := ⟨τ,hτ⟩
  have h := cuspThetaProductSquare_eq_discriminant w
  change cuspComplexThetaTwo τ^8*cuspComplexThetaThree τ^8*cuspComplexThetaFour τ^8/256 =
    ModularForm.discriminant w at h
  intro h₀
  rw [← mul_pow,← mul_pow,show cuspComplexThetaTwo τ*cuspComplexThetaThree τ*
      cuspComplexThetaFour τ=0 from h₀,zero_pow (by decide : (8:ℕ)≠0),zero_div] at h
  exact ModularForm.discriminant_ne_zero w h.symm

private theorem cuspComplexThetaProduct_holo {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ cuspComplexThetaProduct τ :=
  let h := cuspComplexTheta_differentiableAt hτ
  (h.1.mul h.2.1).mul h.2.2

private theorem cuspComplexThetaProduct_S {τ : ℂ} (hτ : 0 < τ.im) :
    cuspComplexThetaProduct (-1/τ) = (-I*τ)^(3/2:ℂ)*cuspComplexThetaProduct τ := by
  obtain ⟨h₂,h₃,h₄⟩ := cuspComplexTheta_invert hτ
  unfold cuspComplexThetaProduct
  rw [h₂,h₃,h₄,show (3/2:ℂ)=((3:ℕ):ℂ)*(1/2) by norm_num,Complex.cpow_nat_mul]
  ring

private theorem cuspComplexThetaProduct_T (τ : ℂ) :
    cuspComplexThetaProduct (τ+1) = Complex.exp (π*I/4)*cuspComplexThetaProduct τ := by
  obtain ⟨h₂,h₃,h₄⟩ := cuspComplexTheta_translate τ
  unfold cuspComplexThetaProduct
  rw [h₂,h₃,h₄]
  ring

private def cuspThetaOneRatio (τ : ℂ) : ℂ := cuspThetaOneDerivative τ/cuspComplexThetaProduct τ

private theorem cuspThetaOneRatio_holo {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ cuspThetaOneRatio τ :=
  (cuspThetaOneDerivative_differentiableAt hτ).div (cuspComplexThetaProduct_holo hτ)
    (cuspComplexThetaProduct_nonzero hτ)

private theorem cuspThetaOneRatio_S {τ : ℂ} (hτ : 0 < τ.im) :
    cuspThetaOneRatio (-1/τ) = cuspThetaOneRatio τ := by
  have hτ₀ : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ,hτ⟩
  have h : (-I*τ)^(3/2:ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ₀))
  rw [cuspThetaOneRatio,cuspThetaOneDerivative_S hτ,cuspComplexThetaProduct_S hτ,
    mul_div_mul_left _ _ h]
  rfl

private theorem cuspThetaOneRatio_T {τ : ℂ} (hτ : 0 < τ.im) :
    cuspThetaOneRatio (τ+1) = cuspThetaOneRatio τ := by
  rw [cuspThetaOneRatio,cuspThetaOneDerivative_T hτ,cuspComplexThetaProduct_T,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  rfl

private theorem cuspThetaOneRatio_limit :
    Tendsto (fun τ : ℍ => cuspThetaOneRatio τ) atImInfty (𝓝 1) := by
  have h₁ := (cuspComplexTheta_normalized_two_limit.mul cuspComplexTheta_limit_three).mul
    cuspComplexTheta_limit_four
  have h := cuspThetaOneNormalized_limit.div h₁ (by norm_num)
  norm_num at h
  refine h.congr fun z => ?_
  change cuspThetaOneNormalized z /
      (jacobiTheta₂ ((z:ℂ)/2) z*cuspComplexThetaThree z*cuspComplexThetaFour z) =
    cuspThetaOneRatio z
  rw [cuspThetaOneRatio,cuspThetaOneDerivative_factor z.2,cuspComplexThetaProduct,
    cuspComplexThetaTwo,
    mul_assoc (Complex.exp (π*I*(z:ℂ)/4)),mul_assoc (Complex.exp (π*I*(z:ℂ)/4)),
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

private theorem cuspThetaOneRatio_eq_one {τ : ℂ} (hτ : 0 < τ.im) :
    cuspThetaOneRatio τ = 1 := by
  let f : ModularForm 𝒮ℒ 0 := cuspLevelOneFromST cuspThetaOneRatio 0
    (fun _ => cuspThetaOneRatio_holo)
    (fun z hz => by simpa only [zpow_zero,one_mul] using cuspThetaOneRatio_S hz)
    (fun _ => cuspThetaOneRatio_T) cuspThetaOneRatio_limit
  obtain ⟨c,hc⟩ := ModularFormClass.levelOne_weight_zero_const f
  have hf (w : ℍ) : cuspThetaOneRatio w = c := congrFun hc w
  have hlim : Tendsto (fun w : ℍ => cuspThetaOneRatio w) atImInfty (𝓝 c) :=
    tendsto_const_nhds.congr fun w => (hf w).symm
  exact (hf ⟨τ,hτ⟩).trans (tendsto_nhds_unique hlim cuspThetaOneRatio_limit)

private theorem cuspComplexThetaProduct_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    cuspComplexThetaProduct τ = 2*ModularForm.eta τ^3 := by
  refine cuspHalfPlane_eqOn_of_imaginary
    (f:=cuspComplexThetaProduct) (g:=fun z => 2*ModularForm.eta z^3)
    (fun _ => cuspComplexThetaProduct_holo)
    (fun _ hz => ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 3).const_mul 2)
    ?_ hτ
  intro r hr
  have h := cuspComplexTheta_imaginary r
  unfold cuspComplexThetaProduct
  rw [h.1,h.2.1,h.2.2,cuspEta_imaginary]
  exact_mod_cast cuspThetaEtaProduct hr

theorem cuspThetaOneDerivative_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    cuspThetaOneDerivative τ = 2*ModularForm.eta τ^3 := by
  have h := (div_eq_iff (cuspComplexThetaProduct_nonzero hτ)).mp (cuspThetaOneRatio_eq_one hτ)
  rw [one_mul,cuspComplexThetaProduct_eq_eta hτ] at h
  exact h

theorem cuspG_eq_thetaOneDerivative {z : ℂ} (hz : 0 < z.im) :
    cuspG z = cuspThetaOneDerivative (2*z)^4/16 := by
  have h : 0 < (2*z).im := by simp [Complex.mul_im]; positivity
  rw [cuspThetaOneDerivative_eq_eta h,cuspG]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
