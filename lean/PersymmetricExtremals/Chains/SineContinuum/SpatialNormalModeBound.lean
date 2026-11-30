import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalModeEndpoints

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Polynomial

noncomputable section

private theorem spatialNormal_wronskian_norm_bound (j : ℕ) {p D r : ℝ} (hr : 0<r)
    (hL : ‖legendreValue j p‖≤D) (hL' : ‖deriv (legendreValue j) p‖≤D)
    (F : ℝ → ℝ) (hF : ‖F p‖≤(1+1/π)/r) (hF' : ‖deriv F p‖≤(1/π)/r) :
    ‖spatialNormalWronskian F j p‖≤((1+2/π)*D)/r := by
  unfold spatialNormalWronskian
  calc
    _ ≤ ‖F p‖*‖deriv (legendreValue j) p‖+‖deriv F p‖*‖legendreValue j p‖ := by
      simpa only [norm_mul] using norm_sub_le (F p*deriv (legendreValue j) p) (deriv F p*legendreValue j p)
    _ ≤ ((1+1/π)/r)*D+((1/π)/r)*D := by
      exact add_le_add (mul_le_mul hF hL' (norm_nonneg _) (by positivity))
        (mul_le_mul hF' hL (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- A fixed Legendre input is bounded at both endpoints and throughout the interval. -/
theorem spatialNormal_mode_input_bound (j : ℕ) : ∃ C : ℝ, ∀ p∈Ioo (0:ℝ) 1, ‖spatialNormalModeInput j p‖≤C := by
  have hL : Continuous (legendreValue j) := (shifted j).continuous
  have hL' := spatialNormal_continuous_legendre_deriv j
  obtain ⟨c,hc⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).image hL).isBounded
  obtain ⟨d,hd⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).image hL').isBounded
  let D := max 0 (max c d)
  have hD : 0≤D := le_max_left _ _
  let A := (1+2/π)*D
  have hA : 0≤A := by dsimp only [A]; positivity
  refine ⟨profileFrequency j^2*D^2+A^2,?_⟩
  intro p hp
  have hp' := reflect_mem hp
  have hL₀ : ‖legendreValue j p‖≤D := by
    have hc' := hc (mem_image_of_mem (legendreValue j) (Ioo_subset_Icc_self hp))
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,← Real.norm_eq_abs] at hc'
    exact hc'.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hL₁ : ‖deriv (legendreValue j) p‖≤D := by
    have hd' := hd (mem_image_of_mem (deriv (legendreValue j)) (Ioo_subset_Icc_self hp))
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,← Real.norm_eq_abs] at hd'
    exact hd'.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB₂ := spatialNormal_reflected_parameter_bounds hp
  have hB₁ := spatialNormal_reflected_parameter_bounds hp'
  change ‖hypergeometricF (1-(1-p))‖≤(1+1/π)/(1-p) ∧ _ at hB₁
  rw [sub_sub_cancel,(spatialNormalF₂_hasDerivAt hp').deriv,sub_sub_cancel,norm_neg] at hB₁
  let W₁ := spatialNormalWronskian hypergeometricF j
  let W₂ := spatialNormalWronskian spatialNormalF₂ j
  have hW₁ : ‖W₁ p‖≤A/(1-p) :=
    spatialNormal_wronskian_norm_bound j hp'.1 hL₀ hL₁ _ hB₁.1 hB₁.2
  have hW₂ : ‖W₂ p‖≤A/p :=
    spatialNormal_wronskian_norm_bound j hp.1 hL₀ hL₁ _ hB₂.1 hB₂.2
  have hProd : ‖spatialWeight p^2*W₁ p*W₂ p‖≤A^2 := by
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg (spatialWeight p))]
    calc
      _ ≤ spatialWeight p^2*(A/(1-p))*(A/p) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hW₁ (sq_nonneg _)) hW₂ (norm_nonneg _)
          (mul_nonneg (sq_nonneg _) (div_nonneg hA hp'.1.le))
      _ = A^2 := by
        rw [show spatialWeight p^2=p*(1-p) from sq_sqrt (mul_nonneg hp.1.le hp'.1.le)]
        field_simp [hp.1.ne',hp'.1.ne']
  have hF := spatialNormal_hypergeometric_ge_one hp
  let J := hypergeometricF p*spatialNormalF₂ p
  have hJ : 1≤J := one_le_mul_of_one_le_of_one_le hF.1 hF.2
  have hJ0 : 0≤J := zero_le_one.trans hJ
  have hP : ‖profileFrequency j^2*(legendreValue j p)^2/J‖≤profileFrequency j^2*D^2 := by
    rw [norm_div,norm_mul,Real.norm_of_nonneg (sq_nonneg (profileFrequency j)),norm_pow,Real.norm_of_nonneg hJ0]
    refine (div_le_self (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hJ).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL₀ 2) (sq_nonneg _)
  have hQ : ‖(spatialWeight p^2*W₁ p*W₂ p)/J^2‖≤A^2 := by
    rw [norm_div,Real.norm_of_nonneg (sq_nonneg J)]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ hJ)).trans hProd
  change ‖profileFrequency j^2*(legendreValue j p)^2/J-spatialWeight p^2*W₁ p*W₂ p/J^2‖≤_
  exact (norm_sub_le _ _).trans (add_le_add hP hQ)

end
end PersymmetricExtremals.Chains.SineContinuum
