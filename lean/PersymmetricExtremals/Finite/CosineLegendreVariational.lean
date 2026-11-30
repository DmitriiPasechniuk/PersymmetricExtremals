import PersymmetricExtremals.Finite.CosineLegendreProfile
import PersymmetricExtremals.Finite.GroundStability

namespace PersymmetricExtremals.Finite.CosineModel

open Real Matrix Set
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem betaModel_spectrum_lt_one (hβ : -1 < β) :
    ∀ x ∈ spectrum ℝ (betaModel hβ n).matrix, x < 1 := by
  intro x hx
  change x ∈ spectrum ℝ (model n (1/2) (betaRight β) (by norm_num) (betaRight_pos hβ)).matrix at hx
  rw [model_spectrum] at hx
  obtain ⟨i,rfl⟩ := hx
  exact cosineNode_lt_one (by norm_num) (betaRight_pos hβ) i

theorem betaGround_pos (hβ : -1 < β) (i : Fin (n+1)) : 0 < betaGround hβ n i :=
  groundState_pos _ (model_irreducible (by norm_num) (betaRight_pos hβ)) i

theorem betaGround_eigen (hβ : -1 < β) :
    (betaModel hβ n).matrix *ᵥ betaGround hβ n =
      topEigenvalue (betaModel hβ n) • betaGround hβ n :=
  groundState_mulVec _ (model_irreducible (by norm_num) (betaRight_pos hβ))

theorem legendreSample_diag_pos (hβ : -1 < β) (i : Fin (n+1)) :
    0 < legendreSample β n i i := by
  let t := legendreNode β n i
  have ht := legendreNode_mem hβ i
  have hl : 0 < leftMode t := zero_lt_one.trans_le (leftMode_log_upper ⟨ht.1.le,ht.2⟩).1
  have hr : 0 < rightMode t := zero_lt_one.trans_le (rightMode_log_upper ⟨ht.1,ht.2.le⟩).1
  change 0 < kernel t t
  rw [kernel_diagonal]
  positivity

theorem legendreSample_ne_zero (hβ : -1 < β) (i : Fin (n+1)) :
    legendreSample β n i ≠ 0 := by
  intro h
  exact (legendreSample_diag_pos hβ i).ne' (congrFun h i)

theorem legendreScale_pos (hβ : -1 < β) (n : ℕ) : 0 < legendreScale β n := by
  have h := legendreNode_mem hβ (0 : Fin (n+1))
  have he : legendreNode β n (0 : Fin (n+1)) = legendreShift β*legendreStep β n := by
    simp [legendreNode]
  rw [he] at h
  exact div_pos (legendreStep_pos hβ n)
    (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi h.1 h.2))

theorem legendreTrial_form_pos (hβ : -1 < β) (i : Fin (n+1)) :
    0 < networkQuadratic (betaModel hβ n) (betaGround hβ n) (legendreSample β n i) :=
  networkQuadratic_pos _ _ (betaModel_spectrum_lt_one hβ) (betaGround_pos hβ)
    (betaGround_eigen hβ) (legendreSample_ne_zero hβ i)

theorem legendreTrial_lower (hβ : -1 < β) (i : Fin (n+1)) :
    (legendreSample β n i i)^2 /
      networkQuadratic (betaModel hβ n) (betaGround hβ n) (legendreSample β n i) ≤
        (betaModel hβ n).green i i/(betaGround hβ n i)^2 := by
  let J := betaModel hβ n
  let u := betaGround hβ n
  let ψ := legendreSample β n i
  have h := groundForm_variational J (betaModel_spectrum_lt_one hβ) u (betaGround_pos hβ) i
  rw [← groundForm_eq_network _ _ _ (betaGround_eigen hβ)]
  exact h.2 ⟨ψ,legendreSample_ne_zero hβ i,rfl⟩

theorem legendreFlow_upper (hβ : -1 < β) (i : Fin (n+1)) :
    (betaModel hβ n).green i i/(betaGround hβ n i)^2 ≤
      (∑ m : Fin n, (legendreEdgeFlow β n i m)^2 /
        edgeConductance (betaModel hβ n) (betaGround hβ n) m) +
      ∑ m, (legendreGroundFlow β n i m)^2 /
        groundConductance (betaModel hβ n) (betaGround hβ n) m := by
  apply network_thomson _ _ (betaGround_eigen hβ) (betaGround_pos hβ)
    (groundState_edgeConductance_pos _ (model_irreducible (by norm_num) (betaRight_pos hβ)))
    (betaModel_spectrum_lt_one hβ) i _ _
  exact legendreFlow_divergence hβ i

theorem legendre_relative_bounds {k Γ Q ρ E : ℝ}
    (hk : 0 < k) (hΓ : 0 < Γ) (hE : 0 ≤ E) (hQ : 0 < Q)
    (hq : Q ≤ k*(Γ+E)) (hlower : Γ^2/Q ≤ ρ) (hupper : ρ ≤ (Γ+E)/k) :
    |ρ/(Γ/k)-1| ≤ E/Γ := by
  have pos : 0 < Γ/k := div_pos hΓ hk
  have hsum : 0 < Γ+E := add_pos_of_pos_of_nonneg hΓ hE
  have hu : ρ/(Γ/k) ≤ 1+E/Γ := by
    refine (div_le_div_of_nonneg_right hupper pos.le).trans_eq ?_
    field_simp [hk.ne',hΓ.ne']
  have hρ : Γ^2/(k*(Γ+E)) ≤ ρ :=
    (div_le_div_of_nonneg_left (sq_nonneg Γ) hQ hq).trans hlower
  have hl : 1-E/Γ ≤ ρ/(Γ/k) := by
    have hlow := div_le_div_of_nonneg_right hρ pos.le
    have he : (Γ^2/(k*(Γ+E)))/(Γ/k) = Γ/(Γ+E) := by
      field_simp [hk.ne',hΓ.ne',hsum.ne']
    rw [he] at hlow
    refine le_trans ?_ hlow
    have hyp : (1-E/Γ)*(Γ+E) ≤ Γ := by
      have eq : (1-E/Γ)*(Γ+E)=Γ-E^2/Γ := by field_simp [hΓ.ne']; ring
      rw [eq]
      exact sub_le_self _ (div_nonneg (sq_nonneg _) hΓ.le)
    exact (le_div_iff₀ hsum).mpr hyp
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

end
end PersymmetricExtremals.Finite.CosineModel
