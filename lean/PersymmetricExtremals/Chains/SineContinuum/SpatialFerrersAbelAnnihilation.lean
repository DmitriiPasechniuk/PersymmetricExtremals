import PersymmetricExtremals.Chains.SineContinuum.SpatialFerrersAdjointMoments
import PersymmetricExtremals.Chains.SineContinuum.ShiftedLegendreL1Uniqueness

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory Polynomial
open scoped Interval
noncomputable section

theorem profileAbelTransform_one {v : ℝ} (hv : v∈Ioc (0:ℝ) 1) :
    profileAbelTransform (fun _ => 1) v = 1 := by
  simp only [profileAbelTransform,one_div,(profileAbel_arcsine_normalization hv).2,inv_mul_cancel₀ pi_ne_zero]

theorem spatialFerrers_abel_profile_angular_pairing (n : ℕ) :
    (∫ θ in (0:ℝ)..π, profileAbelPhi (sin θ^2)*(sin θ*spatialFerrersPairDerivative n θ)) =
      ∫ v in (0:ℝ)..1, profileAbelPhi v*spatialFerrersAbelKernel n v := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn profileAbelPhi_continuousOn
  refine spatialFerrers_abel_angular_pairing n profileAbelPhi B hB ?_
  have hC : ContinuousOn (fun θ => profileAbelPhi (sin θ^2)) (Ioo (0:ℝ) π) :=
    profileAbelPhi_continuousOn.comp (continuous_sin.pow 2).continuousOn
      (fun θ _ => ⟨sq_nonneg _,sin_sq_le_one _⟩)
  exact hC.aestronglyMeasurable measurableSet_Ioo

theorem spatialFerrers_abel_adjoint_difference_integrable (n : ℕ) :
    IntegrableOn (fun s => profileAbelAdjoint (spatialFerrersAbelKernel n) s+legendreValue n s)
      (Ioo (0:ℝ) 1) :=
  (profileAbelAdjoint_integrable (spatialFerrers_abel_kernel_measurable n)
    (spatialFerrers_abel_kernel_integrable n)).add
      ((shifted n).continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self)

theorem spatialFerrers_abel_adjoint_difference_ae_zero (n : ℕ) :
    (fun s => profileAbelAdjoint (spatialFerrersAbelKernel n) s+legendreValue n s)
      =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] 0 := by
  apply shiftedLegendre_ae_eq_zero_of_orthogonal (spatialFerrers_abel_adjoint_difference_integrable n)
  intro k
  have hL := (shifted k).continuous
  have hA := profileAbelAdjoint_integrable (spatialFerrers_abel_kernel_measurable n)
    (spatialFerrers_abel_kernel_integrable n)
  have hAK : IntegrableOn
      (fun s => legendreValue k s*profileAbelAdjoint (spatialFerrersAbelKernel n) s)
      (Ioo (0:ℝ) 1) := by
    apply hA.norm.mono' (hL.aestronglyMeasurable.mul hA.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    change ‖legendreValue k s*profileAbelAdjoint (spatialFerrersAbelKernel n) s‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (spatialNormal_legendre_norm_le_one k (Ioo_subset_Icc_self hs))
  have hKK : IntegrableOn (fun s => legendreValue k s*legendreValue n s) (Ioo (0:ℝ) 1) :=
    (hL.mul (shifted n).continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  simp only [mul_add]
  rw [integral_add hAK hKK,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    spatialFerrers_abel_matching_polynomial_moment,neg_add_cancel]

theorem spatialFerrers_abel_adjoint_difference_polynomial (n : ℕ) (p : ℝ[X]) :
    (∫ s in (0:ℝ)..1, p.eval s*
      (profileAbelAdjoint (spatialFerrersAbelKernel n) s+legendreValue n s))=0 := by
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ _ in Ioo (0:ℝ) 1,(0:ℝ) := by
      apply integral_congr_ae
      filter_upwards [spatialFerrers_abel_adjoint_difference_ae_zero n] with s hs
      change profileAbelAdjoint (spatialFerrersAbelKernel n) s+legendreValue n s=0 at hs
      rw [hs,mul_zero]
    _ = 0 := integral_zero _ _

end
end PersymmetricExtremals.Chains.SineContinuum
