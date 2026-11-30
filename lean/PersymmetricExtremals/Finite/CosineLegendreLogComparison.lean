import PersymmetricExtremals.Finite.CosineLegendreComparison

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

private theorem legendreStep_size_bound_log (hβ : -1 < β) (n : ℕ) :
    legendreStep β n ≤ (4*π/3)/((n:ℝ)+1) := by
  let v := legendreShift β
  let h := legendreStep β n
  have hv : (3/8:ℝ) ≤ v := by
    unfold v legendreShift center betaRight
    linarith only [hβ]
  have hh := legendreStep_pos hβ n
  have hN : 0 < (n:ℝ)+1 := by positivity
  have hs : (3/4)*((n:ℝ)+1) ≤ (n:ℝ)+2*v := by
    linarith only [hv,Nat.cast_nonneg (α := ℝ) n]
  have hs' := mul_le_mul_of_nonneg_right hs hh.le
  rw [legendreStep_mul hβ n] at hs'
  apply (le_div_iff₀ hN).mpr
  nlinarith only [hs']


/-- The half-interval relative comparison with the diagonal logarithm
  retained in the endpoint error. -/
theorem legendreRelativeError_half_log_bound (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ i : Fin (n+1),
      legendreNode β n i ≤ π/2 →
      |legendreRelativeError hβ n i| ≤
        C*(log ((n:ℝ)+1)/((n:ℝ)+1)^2+1/(((i.val:ℝ)+1)^2*legendreLog (legendreNode β n i))) := by
  obtain ⟨A,hA,hA'⟩ := legendreNetwork_residual_bound hβ
  obtain ⟨B,hB,hB'⟩ := legendreResistance_upper hβ
  obtain ⟨F,hF,hF'⟩ := legendreLog_node_bound hβ
  let D := A+B*F+B
  let K := max ((4*π/3)^2) (1:ℝ)
  let C := (4/π)*D*K
  have hD : 0 < D := by dsimp only [D]; positivity
  have hK : 0 < K := one_pos.trans_le (le_max_right _ _)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n hn i hi
  let t := legendreNode β n i
  let ℓ := legendreLog t
  let h := legendreStep β n
  let Γ := kernel t t
  let k := legendreScale β n
  let N₀ := (n:ℝ)+1
  let T := log N₀
  let u := 1/((i.val:ℝ)+1)^2
  let w := ℓ*h^2*T
  let E := D*(w+u)
  let Q := networkQuadratic (betaModel hβ n) (betaGround hβ n) (legendreSample β n i)
  let ρ := (betaModel hβ n).green i i/(betaGround hβ n i)^2
  have hk := legendreScale_pos hβ n
  have hΓ : 0 < Γ := legendreSample_diag_pos hβ i
  have hQ := legendreTrial_form_pos hβ i
  have hρ := legendreTrial_lower hβ i
  have hN₀ : 0 < N₀ := by dsimp [N₀]; positivity
  have hT : 0 ≤ T := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have ht := legendreNode_mem hβ i
  have hℓ₁ : 1 ≤ ℓ := legendreLog_ge_one ht.1 ht.2.le
  have hℓ : 0 < ℓ := one_pos.trans_le hℓ₁
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hE : 0 ≤ E := mul_nonneg hD.le (add_nonneg hw hu)
  have hΓ' := (kernel_log_diagonal ⟨ht.1,hi⟩).1
  have hcmp : ℓ^2*h^2 ≤ F*w := by
    have he := mul_le_mul_of_nonneg_left (hF' n hn i) (show 0 ≤ ℓ*h^2 by positivity)
    change ℓ*h^2*ℓ ≤ ℓ*h^2*(F*T) at he
    dsimp only [w]
    nlinarith only [he]
  have hq : Q ≤ k*(Γ+E) := by
    have H := (abs_le.mp (hA' n hn i hi)).2
    change Q-k*Γ ≤ k*A*(w+u) at H
    have HD : A*(w+u) ≤ E := by
      apply mul_le_mul_of_nonneg_right _ (add_nonneg hw hu)
      dsimp only [D]
      linarith only [mul_nonneg hB.le hF.le,hB]
    have HM := mul_le_mul_of_nonneg_left HD hk.le
    nlinarith only [H,HM]
  have hupper : ρ ≤ (Γ+E)/k := by
    refine (hB' n hn i hi).trans (div_le_div_of_nonneg_right (add_le_add (show Γ ≤ Γ from le_rfl) ?_) hk.le)
    have hc := mul_le_mul_of_nonneg_left (add_le_add hcmp (show u ≤ u from le_rfl)) hB.le
    have hc' : B*(F*w+u) ≤ E := by
      have H₁ := mul_le_mul_of_nonneg_right (show B*F ≤ D by dsimp [D]; linarith only [hA,hB]) hw
      have H₂ := mul_le_mul_of_nonneg_right (show B ≤ D by
        dsimp only [D]
        linarith only [hA,mul_nonneg hB.le hF.le]) hu
      dsimp only [E]
      nlinarith only [H₁,H₂]
    exact hc.trans hc'
  have HE := legendre_relative_bounds hk hΓ hE hQ hq hρ hupper
  have err : legendreRelativeError hβ n i = ρ/(Γ/k)-1 := by
    have he : shiftedSize β (n+1)*legendreProfile β n i=(betaGround hβ n i)^2*(Γ/k) := by
      rw [← betaGround_sq_prefactor hβ i]
      change (betaGround hβ n i)^2*(2*sin (legendreShift β*h)/h)*Γ =
        (betaGround hβ n i)^2*(Γ/(h/(2*sin (legendreShift β*h))))
      rw [div_div_eq_mul_div]
      ring
    change (betaModel hβ n).green i i/(shiftedSize β (n+1)*legendreProfile β n i)-1 =
      ((betaModel hβ n).green i i/(betaGround hβ n i)^2)/(Γ/k)-1
    rw [div_div,he]
  rw [err]
  refine HE.trans ?_
  have hΓ₀ : 0 < (π/4)*ℓ := by positivity
  have hstep : h^2 ≤ (4*π/3)^2/N₀^2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (legendreStep_pos hβ n).le (legendreStep_size_bound_log hβ n) 2
  have hsc : h^2*T ≤ K*(T/N₀^2) := by
    calc
      _ ≤ ((4*π/3)^2/N₀^2)*T := mul_le_mul_of_nonneg_right hstep hT
      _ = (4*π/3)^2*(T/N₀^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have huc : u/ℓ ≤ K*(u/ℓ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right ((4*π/3)^2) (1:ℝ))
      (div_nonneg hu hℓ.le)
  calc
    E/Γ ≤ E/((π/4)*ℓ) := div_le_div_of_nonneg_left hE hΓ₀ hΓ'
    _ = (4/π)*D*(h^2*T+u/ℓ) := by
      dsimp only [E,w]
      field_simp [pi_ne_zero,hℓ.ne']
    _ ≤ (4/π)*D*(K*(T/N₀^2)+K*(u/ℓ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hsc huc) (by positivity)
    _ = _ := by
      dsimp only [C,u,ℓ,t,T,N₀]
      rw [div_div]
      ring

end

end PersymmetricExtremals.Finite.CosineModel
