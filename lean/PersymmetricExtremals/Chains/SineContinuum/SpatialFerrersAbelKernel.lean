import PersymmetricExtremals.Chains.SineContinuum.SpatialFerrersReflection

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory
open scoped Interval
noncomputable section

/-- The printed Abel-variable kernel on the smaller angle chart. -/
def spatialFerrersAbelKernel (n : ℕ) (v : ℝ) : ℝ :=
  let θ := arcsin (sqrt v)
  spatialFerrersPairDerivative n θ/cos θ

private def ferrersSinSquare (θ : ℝ) : ℝ := sin θ^2

private theorem ferrersSinSquare_mono :
    StrictMonoOn ferrersSinSquare (Icc (0:ℝ) (π/2)) := by
  intro a ha b hb hab
  have hA : a ∈ Icc (-(π/2)) (π/2) := ⟨by linarith only [pi_pos,ha.1],ha.2⟩
  have hB : b ∈ Icc (-(π/2)) (π/2) := ⟨by linarith only [pi_pos,hb.1],hb.2⟩
  have ha₀ : 0≤sin a := sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2,pi_pos])
  exact pow_lt_pow_left₀ (strictMonoOn_sin hA hB hab) ha₀ (by decide)

private theorem ferrersSinSquare_image : ferrersSinSquare '' Ioo (0:ℝ) (π/2) = Ioo (0:ℝ) 1 := by
  have hC : Continuous ferrersSinSquare := continuous_sin.pow 2
  rw [hC.continuousOn.image_Ioo_of_strictMonoOn (by linarith [pi_pos]) ferrersSinSquare_mono]
  simp [ferrersSinSquare]

private theorem ferrersSinSquare_deriv (θ : ℝ) :
    HasDerivWithinAt ferrersSinSquare (2*sin θ*cos θ) (Ioo 0 (π/2)) θ := by
  have h := ((hasDerivAt_sin θ).pow 2).hasDerivWithinAt (s:=Ioo 0 (π/2))
  change HasDerivWithinAt ferrersSinSquare _ _ _ at h
  simpa using h

private theorem ferrersAbelKernel_mul_sinSquare_deriv (n : ℕ) {θ : ℝ}
    (hθ : θ∈Ioo (0:ℝ) (π/2)) :
    (2*sin θ*cos θ)*spatialFerrersAbelKernel n (ferrersSinSquare θ) =
      2*(sin θ*spatialFerrersPairDerivative n θ) := by
  have hθπ : θ<π := by linarith only [hθ.2,pi_pos]
  have hθL : -(π/2) < θ := by linarith only [hθ.1,pi_pos]
  have hS : 0≤sin θ := (sin_pos_of_pos_of_lt_pi hθ.1 hθπ).le
  have hC : 0 < cos θ := cos_pos_of_mem_Ioo ⟨hθL,hθ.2⟩
  unfold ferrersSinSquare spatialFerrersAbelKernel
  rw [sqrt_sq hS,arcsin_sin hθL.le hθ.2.le]
  field_simp [hC.ne']

private theorem ferrersWeightedDerivative_integrable (n : ℕ) :
    IntegrableOn (fun θ => sin θ*spatialFerrersPairDerivative n θ) (Ioo (0:ℝ) π) := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le).1
  apply (ferrersWeightedPair_integrable 0 n).congr_uIoo
  rw [uIoo_of_le pi_pos.le]
  intro θ hθ
  dsimp only
  have h0 : legendre 0 (cos θ) = 1 :=
    congrFun spatialNormal_legendreValue_zero ((1-cos θ)/2)
  rw [ferrersFirstAngle_sq_formula 0 (Ioo_subset_Icc_self hθ),h0]
  simp only [one_pow,mul_one,spatialFerrersPairDerivative]

theorem spatialFerrers_abel_kernel_integrable (n : ℕ) :
    IntegrableOn (spatialFerrersAbelKernel n) (Ioo (0:ℝ) 1) := by
  have hM := (ferrersSinSquare_mono.mono Ioo_subset_Icc_self).monotoneOn
  have hS := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun θ _ => ferrersSinSquare_deriv θ) hM (spatialFerrersAbelKernel n)
  rw [ferrersSinSquare_image] at hS
  apply hS.2
  have hI : IntegrableOn (fun θ => 2*(sin θ*spatialFerrersPairDerivative n θ))
      (Ioo (0:ℝ) (π/2)) := ((ferrersWeightedDerivative_integrable n).mono_set
    (Ioo_subset_Ioo_right (by linarith [pi_pos] : π/2≤π))).const_mul 2
  refine hI.congr_fun ?_ measurableSet_Ioo
  intro θ hθ
  exact (ferrersAbelKernel_mul_sinSquare_deriv n hθ).symm

theorem spatialFerrers_abel_angular_pairing (n : ℕ) (f : ℝ → ℝ) (B : ℝ)
    (hB : ∀ v∈Icc (0:ℝ) 1, ‖f v‖≤B)
    (hF : AEStronglyMeasurable (fun θ => f (sin θ^2)) (volume.restrict (Ioo (0:ℝ) π))) :
    (∫ θ in (0:ℝ)..π, f (sin θ^2)*(sin θ*spatialFerrersPairDerivative n θ)) =
      ∫ v in (0:ℝ)..1, f v*spatialFerrersAbelKernel n v := by
  let g (θ : ℝ) := f (sin θ^2)*(sin θ*spatialFerrersPairDerivative n θ)
  let c := π/2
  have hc0 : 0≤c := by unfold c; positivity
  have hc1 : c≤π := by unfold c; linarith [pi_pos]
  have hK := ferrersWeightedDerivative_integrable n
  have hI : IntegrableOn g (Ioo (0:ℝ) π) := by
    apply (hK.norm.const_mul B).mono' (hF.mul hK.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=π))] with θ _
    have hS : sin θ^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg _,sin_sq_le_one θ⟩
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _ hS) (norm_nonneg _)
  have hL := (intervalIntegrable_iff_integrableOn_Ioo_of_le hc0).2
    (hI.mono_set (Ioo_subset_Ioo_right hc1))
  have hR := (intervalIntegrable_iff_integrableOn_Ioo_of_le hc1).2
    (hI.mono_set (Ioo_subset_Ioo_left hc0))
  have hRefl : (∫ θ in (0:ℝ)..c, g (π-θ)) = ∫ θ in (0:ℝ)..c, g θ := by
    rw [intervalIntegral.integral_of_le hc0,intervalIntegral.integral_of_le hc0,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    dsimp only [g]
    rw [sin_pi_sub,spatialFerrers_angle_pair_derivative_reflect n ⟨hθ.1,hθ.2.trans_le hc1⟩]
  have hSplit := intervalIntegral.integral_comp_sub_left (f:=g) (a:=0) (b:=c) π
  rw [sub_zero,show π-c=c by unfold c; ring,hRefl] at hSplit
  have hS := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun θ _ => ferrersSinSquare_deriv θ) (ferrersSinSquare_mono.mono Ioo_subset_Icc_self).monotoneOn
    (fun v => f v*spatialFerrersAbelKernel n v)
  rw [ferrersSinSquare_image] at hS
  have hE (θ : ℝ) (hθ : θ∈Ioo 0 c) :
      (2*sin θ*cos θ) • (f (ferrersSinSquare θ)*spatialFerrersAbelKernel n (ferrersSinSquare θ)) =
        2*g θ := by
    rw [smul_eq_mul,mul_left_comm,ferrersAbelKernel_mul_sinSquare_deriv n hθ]
    unfold g ferrersSinSquare
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hE,integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hc0] at hS
  change ∫ θ in (0:ℝ)..π, g θ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hL hR,← hSplit,hS]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
