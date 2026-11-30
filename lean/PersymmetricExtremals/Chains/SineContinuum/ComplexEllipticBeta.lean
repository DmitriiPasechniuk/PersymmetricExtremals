import PersymmetricExtremals.Chains.SineContinuum.ComplexEllipticEuler

namespace PersymmetricExtremals.Chains.SineContinuum

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- The beta-integral kernel of the same complex Euler parameter function,
with the principal square root. -/
def complexEllipticBetaKernel (z : ℂ) (t : ℝ) : ℂ :=
  ((Real.sqrt (t*(1-t)) : ℝ) : ℂ)⁻¹ * (Complex.sqrt (1-z*(t:ℂ)))⁻¹

private theorem sineSquare_strictMono :
    StrictMonoOn (fun θ : ℝ => Real.sin θ^2) (Icc (0:ℝ) (Real.pi/2)) := by
  intro x hx y hy hxy
  have hx' : x∈Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
  have hy' : y∈Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [hy.1,Real.pi_pos],hy.2⟩
  exact pow_lt_pow_left₀ (Real.strictMonoOn_sin hx' hy' hxy)
    (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,Real.pi_pos])) (by decide)

private theorem sineSquare_image :
    (fun θ : ℝ => Real.sin θ^2) '' Ioo (0:ℝ) (Real.pi/2) = Ioo (0:ℝ) 1 := by
  have hC : Continuous (fun θ : ℝ => Real.sin θ^2) := by fun_prop
  rw [hC.continuousOn.image_Ioo_of_strictMonoOn (by positivity) sineSquare_strictMono]
  simp

private theorem sineSquare_hasDerivWithinAt (θ : ℝ) :
    HasDerivWithinAt (fun x : ℝ => Real.sin x^2) (2*Real.sin θ*Real.cos θ)
      (Ioo 0 (Real.pi/2)) θ := by
  have h := ((Real.hasDerivAt_sin θ).pow 2).hasDerivWithinAt (s:=Ioo 0 (Real.pi/2))
  change HasDerivWithinAt (fun x : ℝ => Real.sin x^2) _ _ _ at h
  convert h using 1
  ring

private theorem eulerBeta_jacobian (z : ℂ) {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) (Real.pi/2)) :
    |2*Real.sin θ*Real.cos θ| • complexEllipticBetaKernel z (Real.sin θ^2) =
      (2:ℂ)*(Complex.sqrt (1-z*(Real.sin θ^2:ℝ)))⁻¹ := by
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
  have hR : Real.sin θ^2*(1-Real.sin θ^2) = (Real.sin θ*Real.cos θ)^2 := by
    rw [show 1-Real.sin θ^2=Real.cos θ^2 by linarith [Real.sin_sq_add_cos_sq θ],mul_pow]
  rw [complexEllipticBetaKernel,hR,Real.sqrt_sq (mul_nonneg hs.le hc.le),
    abs_of_pos (by positivity : 0 < 2*Real.sin θ*Real.cos θ),Complex.real_smul]
  push_cast
  let S := Complex.sin (θ:ℂ)*Complex.cos (θ:ℂ)
  have hS : S ≠ 0 := by
    unfold S
    rw [← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hs.ne' hc.ne')
  calc
    _ = (2:ℂ)*(S*S⁻¹)*(1-z*Complex.sin (θ:ℂ)^2).sqrt⁻¹ := by unfold S; ring
    _ = _ := by rw [mul_inv_cancel₀ hS,mul_one]

theorem complexEllipticF_beta (z : ℂ) :
    complexEllipticF z = (Real.pi:ℂ)⁻¹ * ∫ t in Ioo (0:ℝ) 1, complexEllipticBetaKernel z t := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ => sineSquare_hasDerivWithinAt θ) (sineSquare_strictMono.mono Ioo_subset_Icc_self).injOn
    (complexEllipticBetaKernel z)
  rw [sineSquare_image,setIntegral_congr_fun measurableSet_Ioo
    (fun θ hθ => eulerBeta_jacobian z hθ)] at h
  rw [complexEllipticF_angle,h,integral_const_mul,
    intervalIntegral.integral_of_le (by positivity),integral_Ioc_eq_integral_Ioo]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
