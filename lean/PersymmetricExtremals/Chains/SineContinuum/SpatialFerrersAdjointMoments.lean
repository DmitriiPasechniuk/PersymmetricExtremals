import PersymmetricExtremals.Chains.SineContinuum.SpatialFerrersAbelAdjoint

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory Polynomial
open scoped Interval
noncomputable section

private theorem legendreValue_on_abelChart (k : ℕ) :
    legendreValue k = fun s => legendre k (1-2*s) := by
  funext s
  simp only [legendreValue,legendre,show (1-(1-2*s))/2=s by ring]

theorem spatialFerrers_abel_polynomial_moment (k n : ℕ) :
    (∫ s in (0:ℝ)..1, legendreValue k s*profileAbelAdjoint (spatialFerrersAbelKernel n) s) =
      if k=n then -(1/(2*(n:ℝ)+1)) else 0 := by
  have hM : Measurable (legendreValue k) := (shifted k).continuous.measurable
  have hB (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : ‖legendreValue k s‖≤1 :=
    spatialNormal_legendre_norm_le_one k (Ioo_subset_Icc_self hs)
  have hA := profileAbelAdjoint_pairing (spatialFerrers_abel_kernel_measurable n)
    (spatialFerrers_abel_kernel_integrable n) hM hB
  let f := profileAbelTransform (legendreValue k)
  have hfB (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : ‖f v‖≤1 := by
    rcases hv.1.eq_or_lt with hv₀ | hv₀
    · simp [f,← hv₀,profileAbelTransform]
    let θ := arcsin (sqrt v)
    have hS : sqrt v ≤ 1 := by simpa only [sqrt_one] using sqrt_le_sqrt hv.2
    have hθ : θ∈Ioo (0:ℝ) π :=
      ⟨arcsin_pos.mpr (sqrt_pos_of_pos hv₀),
        (arcsin_le_pi_div_two _).trans_lt (by linarith [pi_pos])⟩
    have hSin : sin θ^2=v := by
      unfold θ
      rw [sin_arcsin (by linarith [sqrt_nonneg v]) hS,sq_sqrt hv.1]
    have hs : (1-cos θ)/2∈Icc (0:ℝ) 1 :=
      ⟨by linarith [cos_le_one θ],by linarith [neg_one_le_cos θ]⟩
    have hp := spatialNormal_legendre_norm_le_one k hs
    change ‖legendre k (cos θ)‖≤1 at hp
    unfold f
    rw [← hSin,legendreValue_on_abelChart,(profileAbel_legendre (n:=k) hθ).2, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hp
  have hFE (θ : ℝ) (hθ : θ∈Ioo (0:ℝ) π) : f (sin θ^2)=legendre k (cos θ)^2 := by
    unfold f
    rw [legendreValue_on_abelChart,(profileAbel_legendre (n:=k) hθ).2]
  have hF : AEStronglyMeasurable (fun θ => f (sin θ^2)) (volume.restrict (Ioo (0:ℝ) π)) := by
    have hC : Continuous (fun θ => legendre k (cos θ)^2) := by
      unfold legendre
      exact ((shifted k).continuous.comp (by fun_prop)).pow 2
    apply hC.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact (hFE θ hθ).symm
  rw [hA,← spatialFerrers_abel_angular_pairing n f 1 hfB hF]
  rw [← ferrersAngle_biorthogonality k n]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le pi_pos.le]
  intro θ hθ
  dsimp only
  rw [hFE θ hθ,ferrersFirstAngle_sq_formula k (Ioo_subset_Icc_self hθ)]
  unfold spatialFerrersPairDerivative
  ring

theorem spatialFerrers_abel_matching_polynomial_moment (k n : ℕ) :
    (∫ s in (0:ℝ)..1, legendreValue k s*profileAbelAdjoint (spatialFerrersAbelKernel n) s) =
      -(∫ s in (0:ℝ)..1, legendreValue k s*legendreValue n s) := by
  rw [spatialFerrers_abel_polynomial_moment]
  by_cases h : k=n
  · subst k
    rw [ite_eq_left rfl]
    rw [← legendre_norm]
    unfold legendreNorm polynomialIntegral
    change -(∫ s in (0:ℝ)..1, (shifted n*shifted n).eval s) = _
    simp only [eval_mul,legendreValue]
  · rw [ite_eq_right h,legendre_orthogonal h,neg_zero]

end
end PersymmetricExtremals.Chains.SineContinuum
