import PersymmetricExtremals.Chains.SineContinuum.CuspThetaEtaAxis
import PersymmetricExtremals.Chains.SineContinuum.CuspAxisIdentity
import PersymmetricExtremals.Chains.SineContinuum.ThetaArticle

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex
open scoped Real

noncomputable section

private theorem cuspEtaAxis_pos {v : ℝ} (hv : 0 < v) : 0 < cuspEtaAxis v := by
  refine lt_of_le_of_ne (cuspEtaAxis_nonneg hv) ?_
  intro h
  have hn := ModularForm.eta_ne_zero (z:=cuspImaginary v) (by simpa using hv)
  rw [cuspEta_imaginary, ← h, ofReal_zero] at hn
  exact hn rfl

theorem cuspThetaTwo_etaAxis_ratio {v : ℝ} (hv : 0 < v) :
    thetaTwo v = 2*cuspEtaAxis (2*v)^2/cuspEtaAxis v := by
  have h₂v : 0 < 2*v := by positivity
  have hA : cuspEtaAxis v^3 = thetaTwo v*thetaFour (2*v)^2/2 := by
    have h := cuspThetaEtaProduct hv
    rw [mul_assoc,thetaThree_mul_thetaFour hv] at h
    linarith
  have hB : cuspEtaAxis (2*v)^3 = thetaTwo v^2*thetaFour (2*v)/4 := by
    have h := cuspThetaEtaProduct h₂v
    have hT := thetaTwo_duplication hv
    rw [show thetaTwo (2*v)*thetaThree (2*v) = thetaTwo v^2/2 by linarith] at h
    linarith
  have hPos : 0 < cuspEtaAxis v := cuspEtaAxis_pos hv
  apply (pow_left_inj₀ (show 0 ≤ thetaTwo v from (gaussianTheta_positive (1/2) hv).le)
    (show 0 ≤ 2*cuspEtaAxis (2*v)^2/cuspEtaAxis v by positivity) (by decide : (3:ℕ)≠0)).mp
  rw [div_pow,mul_pow]
  apply (eq_div_iff (pow_ne_zero _ hPos.ne')).mpr
  rw [hA,show (cuspEtaAxis (2*v)^2)^3 = (cuspEtaAxis (2*v)^3)^2 by ring,hB]
  ring

theorem cuspThetaFour_etaAxis_ratio {v : ℝ} (hv : 0 < v) :
    thetaFour v = cuspEtaAxis (v/2)^2/cuspEtaAxis v := by
  have hhalf : 0 < v/2 := by positivity
  have hA : cuspEtaAxis (v/2)^3 = thetaTwo (v/2)*thetaFour v^2/2 := by
    have h := cuspThetaEtaProduct hhalf
    have hd := thetaThree_mul_thetaFour hhalf
    rw [show 2*(v/2)=v by ring] at hd
    rw [mul_assoc,hd] at h
    linarith
  have h2 := thetaTwo_duplication hhalf
  rw [show 2*(v/2)=v by ring] at h2
  have hPos : 0 < cuspEtaAxis v := cuspEtaAxis_pos hv
  apply (pow_left_inj₀ (thetaFour_positive hv).le
    (show 0 ≤ cuspEtaAxis (v/2)^2/cuspEtaAxis v by positivity) (by decide : (3:ℕ)≠0)).mp
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero _ hPos.ne')).mpr
  rw [show (cuspEtaAxis (v/2)^2)^3 = (cuspEtaAxis (v/2)^3)^2 by ring,hA,
    div_pow,mul_pow,h2]
  have h := cuspThetaEtaProduct hv
  linear_combination (-thetaFour v^3/2)*h

theorem cuspThetaTwo_eta_ratio {z : ℂ} (hz : 0 < z.im) :
    cuspComplexThetaTwo z = 2*ModularForm.eta (2*z)^2/ModularForm.eta z := by
  refine cuspHalfPlane_eqOn_of_imaginary
    (f:=cuspComplexThetaTwo) (g:=fun w => 2*ModularForm.eta (2*w)^2/ModularForm.eta w)
    (fun w hw => (cuspComplexTheta_differentiableAt hw).1) ?_ ?_ hz
  · intro w hw
    have hw₂ : 0 < (2*w).im := by simp [Complex.mul_im]; positivity
    have hd : DifferentiableAt ℂ (fun w => ModularForm.eta (2*w)) w :=
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw₂).comp w (by fun_prop)
    exact ((hd.pow 2).const_mul 2).div (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw)
      (ModularForm.eta_ne_zero hw)
  · intro v hv
    have hco : 2*cuspImaginary v = cuspImaginary (2*v) := by
      unfold cuspImaginary
      push_cast
      ring
    rw [(cuspComplexTheta_imaginary v).1,hco,cuspEta_imaginary,cuspEta_imaginary]
    exact_mod_cast cuspThetaTwo_etaAxis_ratio hv

end
end PersymmetricExtremals.Chains.SineContinuum
