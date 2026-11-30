import PersymmetricExtremals.Chains.SineContinuum.CuspThetaModularEisenstein
import PersymmetricExtremals.Chains.SineContinuum.ThetaPoisson

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex
open UpperHalfPlane hiding I
open scoped Real

noncomputable section

/-- The real value of Dedekind's eta product on the positive imaginary axis. -/
def cuspEtaAxis (v : ℝ) : ℝ :=
  Real.exp (-π*v/12) * ∏' n : ℕ, (1-Real.exp (-2*π*v)^(n+1))

private theorem qParam_cuspImaginary (k v : ℝ) :
    Function.Periodic.qParam k (cuspImaginary v) = (Real.exp (-2*π*v/k) : ℂ) := by
  rw [Function.Periodic.qParam,cuspImaginary,Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (2*(π:ℂ)*(v:ℂ)/(k:ℂ))*I_sq

theorem cuspEta_imaginary (v : ℝ) :
    ModularForm.eta (cuspImaginary v) = (cuspEtaAxis v : ℂ) := by
  let q := Real.exp (-2*π*v)
  unfold ModularForm.eta cuspEtaAxis
  rw [qParam_cuspImaginary, show -2*π*v/24 = -π*v/12 by ring]
  change ((Real.exp (-π*v/12):ℝ):ℂ) * (∏' n : ℕ, (1-(Function.Periodic.qParam 1
    (cuspImaginary v))^(n+1))) =
    ((Real.exp (-π*v/12)*(∏' n : ℕ, (1-q^(n+1))):ℝ):ℂ)
  rw [qParam_cuspImaginary, div_one, ofReal_mul]
  congr 1
  have h := Complex.isometry_ofReal.isClosedEmbedding.map_tprod
    (fun n : ℕ => 1-q^(n+1)) (L := SummationFilter.unconditional ℕ) (g := Complex.ofRealHom)
  change ((∏' n : ℕ, (1-q^(n+1)) : ℝ):ℂ) = ∏' n : ℕ, ((1-q^(n+1):ℝ):ℂ) at h
  simpa only [ofReal_sub, ofReal_one, ofReal_pow, q] using h.symm

theorem cuspEtaAxis_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ cuspEtaAxis v := by
  have hq : Real.exp (-2*π*v) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos hv])
  unfold cuspEtaAxis
  refine mul_nonneg (Real.exp_pos _).le (tprod_nonneg fun n => sub_nonneg.mpr ?_)
  exact pow_le_one₀ (Real.exp_pos _).le hq.le

theorem cuspThetaEtaProduct {v : ℝ} (hv : 0 < v) :
    thetaTwo v*thetaThree v*thetaFour v = 2*cuspEtaAxis v^3 := by
  have hi : 0 < (cuspImaginary v).im := by simpa using hv
  have h := cuspThetaProductSquare_eq_discriminant ⟨cuspImaginary v,hi⟩
  change cuspComplexThetaTwo (cuspImaginary v)^8*cuspComplexThetaThree (cuspImaginary v)^8*
    cuspComplexThetaFour (cuspImaginary v)^8/256 = ModularForm.eta (cuspImaginary v)^24 at h
  obtain ⟨h₂,h₃,h₄⟩ := cuspComplexTheta_imaginary v
  rw [h₂,h₃,h₄,cuspEta_imaginary] at h
  have he : (thetaTwo v*thetaThree v*thetaFour v)^8/256 = cuspEtaAxis v^24 := by
    simp only [mul_pow]
    exact_mod_cast h
  have hP : 0 ≤ thetaTwo v*thetaThree v*thetaFour v :=
    mul_nonneg (mul_nonneg (gaussianTheta_positive (1/2) hv).le
      (gaussianTheta_positive 0 hv).le) (thetaFour_positive hv).le
  have hE : 0 ≤ cuspEtaAxis v := cuspEtaAxis_nonneg hv
  apply (pow_left_inj₀ hP (show 0 ≤ 2*cuspEtaAxis v^3 by positivity)
    (show (8:ℕ) ≠ 0 by decide)).mp
  rw [show (2*cuspEtaAxis v^3)^8 = 256*cuspEtaAxis v^24 by ring]
  linarith only [he]

theorem cuspThetaEtaFourths {v : ℝ} (hv : 0 < v) :
    ((thetaTwo v^4*thetaThree v^4*thetaFour v^4 : ℝ):ℂ) =
      16*cuspG (cuspImaginary (v/2)) := by
  have h := congrArg (·^4) (cuspThetaEtaProduct hv)
  have hG : cuspG (cuspImaginary (v/2)) = (cuspEtaAxis v:ℂ)^12 := by
    rw [cuspG, show 2*cuspImaginary (v/2) = cuspImaginary v by
      simp only [cuspImaginary,ofReal_div,ofReal_ofNat]; ring, cuspEta_imaginary]
  rw [hG, ← ofReal_pow, ← ofReal_ofNat, ← ofReal_mul, ofReal_inj]
  simpa only [mul_pow, ← pow_mul, show (2:ℝ)^4 = 16 by norm_num] using h

end
end PersymmetricExtremals.Chains.SineContinuum
