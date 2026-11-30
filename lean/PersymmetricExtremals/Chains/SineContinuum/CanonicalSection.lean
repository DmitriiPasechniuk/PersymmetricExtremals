import PersymmetricExtremals.Chains.SineContinuum.CanonicalGround
import PersymmetricExtremals.Chains.SineContinuum.CanonicalProfile

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology
noncomputable section

/-- The differential expression of the canonical operator in the physical coordinate (t). -/
def canonicalDifferential (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv (deriv f) t - (π^2 / (4*sin (π*t)^2))*f t

theorem canonicalDifferential_modes (j : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    canonicalDifferential (upsilon j) t = mu j * upsilon j t := by
  have h : deriv (upsilon j) =ᶠ[𝓝 t] upsilon₁ j := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (upsilon_derivative j hs).deriv
  unfold canonicalDifferential
  rw [h.deriv_eq, (upsilon₁_derivative j ht).deriv]
  exact upsilon_explicit_ode j ht

theorem canonicalDifferential_zero_modes {t : ℝ} (ht : t ∈ Ioo 0 1) :
    canonicalDifferential l t = 0 ∧ canonicalDifferential r t = 0 := by
  have hl : deriv l =ᶠ[𝓝 t] l₁ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (l_derivative hs).deriv
  have hr : deriv r =ᶠ[𝓝 t] r₁ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (r_derivative hs).deriv
  unfold canonicalDifferential
  rw [hl.deriv_eq, hr.deriv_eq, (l₁_derivative ht).deriv, (r₁_derivative ht).deriv]
  constructor
  · simpa only [potential, neg_add_rev, neg_zero, sub_eq_add_neg, add_comm] using congrArg Neg.neg (l_ode ht)
  · simpa only [potential, neg_add_rev, neg_zero, sub_eq_add_neg, add_comm] using congrArg Neg.neg (r_ode ht)

theorem canonicalGreen_principal {s : ℝ} (hs : s ∈ Ioo 0 1) :
    Tendsto (fun t => green t s / l t) (𝓝[>] (0 : ℝ)) (𝓝 (r s/2)) ∧
      Tendsto (fun t => green t s / r t) (𝓝[<] (1 : ℝ)) (𝓝 (l s/2)) := by
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs.1] with t ht
    simp only [green, min_eq_left ht.2.le, max_eq_right ht.2.le]
    field_simp [(l_positive ⟨ht.1,ht.2.trans hs.2⟩).ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
    simp only [green, min_eq_right ht.1.le, max_eq_left ht.1.le]
    field_simp [(r_positive ⟨hs.1.trans ht.1,ht.2⟩).ne']

theorem canonicalGreen_derivative_jump {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivWithinAt (fun t => green t s) ((1/2)*l₁ s*r s) (Iic s) s ∧
    HasDerivWithinAt (fun t => green t s) ((1/2)*l s*r₁ s) (Ici s) s ∧
    (1/2)*l s*r₁ s - (1/2)*l₁ s*r s = -1 := by
  have hw : l₁ s*r s-l s*r₁ s = 2 := wronskian_eq_two hs
  refine ⟨?_, ?_, by linarith only [hw]⟩
  · apply (((l_derivative hs).const_mul (1/2 : ℝ)).mul_const (r s)).hasDerivWithinAt.congr
    · intro t ht
      have hts : t ≤ s := ht
      simp only [green, min_eq_left hts, max_eq_right hts]
    · simp only [green, min_self, max_self]
  · apply ((r_derivative hs).const_mul ((1/2 : ℝ)*l s)).hasDerivWithinAt.congr
    · intro t ht
      have hst : s ≤ t := ht
      simp only [green, min_eq_right hst, max_eq_left hst]
    · simp only [green, min_self, max_self]

theorem canonicalRatio_strictMono : StrictMonoOn (fun t => l t / r t) (Ioo (0 : ℝ) 1) := by
  intro t ht s hs hts
  change l t/r t < l s/r s
  rw [← exp_twice_X ht, ← exp_twice_X hs]
  exact exp_lt_exp.mpr (by linarith [X_strictMono ht hs hts])

theorem canonicalRatio_limits :
    Tendsto (fun t => l t/r t) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun t => l t/r t) (𝓝[<] (1 : ℝ)) atTop := by
  have hbot : Tendsto (fun u : ℝ => 2*u) atBot atBot := by
    apply tendsto_atBot.2
    intro c
    filter_upwards [eventually_le_atBot (c/2)] with u hu
    linarith
  have htop : Tendsto (fun u : ℝ => 2*u) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop (c/2)] with u hu
    linarith
  constructor
  · apply (tendsto_exp_atBot.comp (hbot.comp X_left_limit)).congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact exp_twice_X ht
  · apply (tendsto_exp_atTop.comp (htop.comp X_right_limit)).congr'
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact exp_twice_X ht

theorem canonicalGreen_ordered {t s : ℝ} (ht : t ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) (hts : t ≤ s) :
    2 * green t s = l t * r s ∧
      l t * r s = sqrt (sineDensity t * sineDensity s) *
        sqrt ((l t * r s) / (r t * l s)) := by
  constructor
  · simp only [green, min_eq_left hts, max_eq_right hts]
    ring
  · have hden : 0 < r t * l s := mul_pos (r_positive ht) (l_positive hs)
    have hprod : 0 < l t * r s := mul_pos (l_positive ht) (r_positive hs)
    have hp : 0 ≤ sineDensity t * sineDensity s := by
      rw [sineDensity_eq_phi ht, sineDensity_eq_phi hs]
      exact mul_nonneg (SineJacobi.phi_pos ht).le (SineJacobi.phi_pos hs).le
    rw [← sqrt_mul hp, sineDensity_eq_phi ht, sineDensity_eq_phi hs, phi_product, phi_product]
    have h : l t * r t * (l s * r s) * (l t * r s / (r t * l s)) = (l t * r s)^2 := by
      field_simp [hden.ne', (r_positive ht).ne', (l_positive hs).ne']
    rw [h, sqrt_sq hprod.le]

private theorem canonicalGround_left_at_coordinate {t : ℝ} (ht : t ∈ Ioo 0 1) :
    canonicalGround (X t) * exp (-X t) = sqrt (sin (π*t)) / l t := by
  have hp := (sin_interior_pos ht).le
  have hl := (l_positive ht).ne'
  have hr := (r_positive ht).ne'
  have he : exp (-X t) = sqrt (l t/r t)⁻¹ := by
    rw [X_log_ratio ht, show -(1/2 * log (l t / r t)) = -log (l t/r t)/2 by ring,
      exp_half, exp_neg, exp_log (div_pos (l_positive ht) (r_positive ht))]
  rw [canonicalGround_X ht, he, ← sqrt_mul (div_nonneg hp
    ((sineDensity_eq_phi ht).symm ▸ (SineJacobi.phi_pos ht).le)), sineDensity_eq_phi ht, phi_product]
  have h : sin (π*t) / (l t*r t) * (l t/r t)⁻¹ = sin (π*t)/(l t)^2 := by
    field_simp [hl,hr]
  rw [h, sqrt_div hp, sqrt_sq (l_positive ht).le]

private theorem canonicalGround_right_at_coordinate {t : ℝ} (ht : t ∈ Ioo 0 1) :
    canonicalGround (X t) * exp (X t) = sqrt (sin (π*t)) / r t := by
  have hp := (sin_interior_pos ht).le
  have hl := (l_positive ht).ne'
  have hr := (r_positive ht).ne'
  have he : exp (X t) = sqrt (l t/r t) := by
    rw [X_log_ratio ht, show 1/2 * log (l t / r t) = log (l t/r t)/2 by ring,
      exp_half, exp_log (div_pos (l_positive ht) (r_positive ht))]
  rw [canonicalGround_X ht, he, ← sqrt_mul (div_nonneg hp
    ((sineDensity_eq_phi ht).symm ▸ (SineJacobi.phi_pos ht).le)), sineDensity_eq_phi ht, phi_product]
  have h : sin (π*t) / (l t*r t) * (l t/r t) = sin (π*t)/(r t)^2 := by
    field_simp [hl,hr]
  rw [h, sqrt_div hp, sqrt_sq (r_positive ht).le]

theorem canonicalGround_ratio_limits :
    Tendsto (fun t => sqrt (sin (π*t)) / l t) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun t => sqrt (sin (π*t)) / r t) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  constructor
  · refine (canonicalGround_left_limit.comp X_left_limit).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact canonicalGround_left_at_coordinate ht
  · refine (canonicalGround_right_limit.comp X_right_limit).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact canonicalGround_right_at_coordinate ht

end
end PersymmetricExtremals.Chains.SineContinuum
