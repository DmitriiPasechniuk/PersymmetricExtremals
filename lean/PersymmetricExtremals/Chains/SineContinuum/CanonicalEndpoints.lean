import PersymmetricExtremals.Chains.SineContinuum.CanonicalSection

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology
noncomputable section

theorem r_principal_limit :
    Tendsto (fun t => r t / sqrt (1-t)) (𝓝[<] (1 : ℝ)) (𝓝 (sqrt π)) :=
  l_boundary.comp reflect_left

/-- Both nonprincipal solutions have the logarithmic scale at their respective endpoints. -/
theorem canonicalNonprincipal_bounds :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      (∀ᶠ t in 𝓝[>] (0 : ℝ),
        c*sqrt t*(-log t) ≤ r t ∧ r t ≤ C*sqrt t*(-log t)) ∧
      (∀ᶠ t in 𝓝[<] (1 : ℝ),
        c*sqrt (1-t)*(-log (1-t)) ≤ l t ∧ l t ≤ C*sqrt (1-t)*(-log (1-t))) := by
  obtain ⟨b,hb,hbnd⟩ := exists_endpoint_bounds
  let A := correctedRatio (1/π) b
  let B := correctedRatio (4/π) b
  let c := sqrt (π/2) / (2*π)
  let C := sqrt (2*π) * (8/π)
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c,hc,C,hC, ?_⟩
  have H : Tendsto (fun t : ℝ => -log t) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hl : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c * sqrt t * (-log t) ≤ r t ∧ r t ≤ C * sqrt t * (-log t) := by
    filter_upwards [Ioo_mem_nhdsGT hb.1, (tendsto_atTop.1 H) (max (2*π*|A|) (π*|B|))]
      with t ht hmax
    have hb_t : t ∈ Ioc (0 : ℝ) b := ⟨ht.1,ht.2.le⟩
    have hi : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1,ht.2.trans hb.2⟩
    have hs := log_neg hi.1 hi.2
    have hA : 2*π*|A| ≤ -log t := (le_max_left _ _).trans hmax
    have hB : π*|B| ≤ -log t := (le_max_right _ _).trans hmax
    have h₁ : (-log t)/(2*π) ≤ ratio t := by
      refine le_trans ?_ (ratio_log_bounds hb hbnd t hb_t).1
      change (-log t)/(2*π) ≤ A - (1/π)*log t
      field_simp [pi_pos]
      nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le A) (by positivity : 0 ≤ 2*π)]
    have h₂ : ratio t ≤ (8/π)*(-log t) := by
      refine le_trans (ratio_log_bounds hb hbnd t hb_t).2 ?_
      change B - (4/π)*log t ≤ (8/π)*(-log t)
      field_simp [pi_pos]
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self B) pi_pos.le]
    have hLlo : sqrt (π/2)*sqrt t ≤ l t := by
      calc
        sqrt (π/2)*sqrt t = sqrt ((π/2)*t) := (sqrt_mul (by positivity) _).symm
        _ ≤ sqrt (l t^2) := sqrt_le_sqrt (hbnd t hb_t).1
        _ = l t := sqrt_sq (l_positive hi).le
    have hLhi : l t ≤ sqrt (2*π)*sqrt t := by
      calc
        l t = sqrt (l t^2) := (sqrt_sq (l_positive hi).le).symm
        _ ≤ sqrt (2*π*t) := sqrt_le_sqrt (hbnd t hb_t).2
        _ = sqrt (2*π)*sqrt t := sqrt_mul (by positivity) _
    have hR : r t = l t * ratio t := by
      unfold ratio
      field_simp [(l_positive hi).ne']
    constructor
    · calc
        c * sqrt t * (-log t) = (sqrt (π/2)*sqrt t)*((-log t)/(2*π)) := by unfold c; ring
        _ ≤ l t * ratio t := mul_le_mul hLlo h₁ (div_nonneg (by linarith) (by positivity))
          (l_positive hi).le
        _ = r t := hR.symm
    · calc
        r t = l t * ratio t := hR
        _ ≤ (sqrt (2*π)*sqrt t)*((8/π)*(-log t)) :=
          mul_le_mul hLhi h₂ (div_pos (r_positive hi) (l_positive hi)).le (by positivity)
        _ = C * sqrt t * (-log t) := by unfold C; ring
  exact ⟨hl, (reflect_left.eventually hl).mono (fun t ht => by simpa [r] using ht)⟩

end
end PersymmetricExtremals.Chains.SineContinuum
