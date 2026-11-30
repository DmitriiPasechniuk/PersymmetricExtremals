import PersymmetricExtremals.Finite.CosineGround
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace PersymmetricExtremals.Finite.CosineModel

open Real Filter
open scoped Topology
noncomputable section

/-- The exact sampled Legendre form, including the midpoint correction and
the endpoint leakage of the finite chain. -/
theorem betaModel_sampled_form {β : ℝ} (hβ : -1 < β) (n : ℕ) (ψ : ℝ → ℝ) :
    let d := betaRight β
    let v := center (1/2) d
    let h := step n (1/2) d
    let s := fun m : ℕ => ((m:ℝ)+v)*h
    let S := fun m : ℕ => ((m:ℝ)+v+1/2)*h
    let τ := v-1/2
    networkQuadratic (betaModel hβ n) (betaGround hβ n) (fun i => ψ (s i)) =
      h/(2*sin (v*h)) *
        ((∑ m : Fin (n+1), h * sin (s m) * (2*(1-cos (h/2))/h^2) * ψ (s m)^2) +
          ∑ m : Fin n, h*(sin (S m)-sin (τ*h)^2/sin (S m)) *
            ((ψ (s m.succ)-ψ (s m.castSucc))/h)^2) := by
  intro d v h s S τ
  have hd : 0 < d := betaRight_pos hβ
  have hγ : (0 : ℝ) < 1/2 := by norm_num
  have hh : 0 < h := step_pos hγ hd
  have hvp : 0 < v := by dsimp [v, center]; positivity
  have hvN : v < size n (1/2) d := by
    dsimp [v, center, size]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hv : sin (v*h) ≠ 0 := (sine_pos hγ hd hvp hvN).ne'
  have hTop : topEigenvalue (betaModel hβ n) = cos (h/2) := by
    rw [model_topEigenvalue hγ hd]
    unfold topNode
    congr 1
    change (1/2 : ℝ)*h = h/2
    ring
  rw [networkQuadratic, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro m _
    rw [groundConductance, hTop]
    have hm : (betaGround hβ n m)^2 = sin (s m)/sin (v*h) := half_ground_square hd m
    rw [hm]
    field_simp [hh.ne', hv]
  · apply Finset.sum_congr rfl
    intro m _
    have hm : (m.val:ℝ)+1 ≤ n := by
      exact_mod_cast (show m.val+1 ≤ n from m.isLt)
    have hS : sin (S m) ≠ 0 := by
      apply (sine_pos hγ hd (s := m.val+v+1/2) ?_ ?_).ne'
      · positivity
      · dsimp [v, center, size]
        linarith
    have he : edgeConductance (betaModel hβ n) (betaGround hβ n) m =
        (sin (S m)^2-sin (τ*h)^2)/(2*sin (v*h)*sin (S m)) :=
      half_conductance_sine_difference hd m
    rw [he, div_pow]
    field_simp [hh.ne', hv, hS]

/-- The continuum leakage coefficient is the limiting normalized finite leakage. -/
theorem cosine_leakage_limit :
    Tendsto (fun h : ℝ => (1-cos (h/2))/h^2) (𝓝[≠] 0) (𝓝 (1/8 : ℝ)) := by
  have hd := (hasDerivAt_sin ((0 : ℝ)/4)).comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 4)
  have hd' : HasDerivAt (fun h : ℝ => sin (h/4)) (1/4) 0 := by
    simpa [Function.comp_def] using hd
  have hs : Tendsto (fun h : ℝ => sin (h/4)/h) (𝓝[≠] 0) (𝓝 (1/4 : ℝ)) := by
    simpa [div_eq_mul_inv, mul_comm] using hd'.tendsto_slope_zero
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).mul (hs.pow 2)
  have he : (fun h : ℝ => 2*(sin (h/4)/h)^2) = fun h => (1-cos (h/2))/h^2 := by
    funext h
    rw [div_pow, sin_sq_eq_half_sub, show (2:ℝ)*(h/4)=h/2 by ring]
    ring
  change Tendsto (fun h : ℝ => 2*(sin (h/4)/h)^2) _ (𝓝 ((2:ℝ)*(1/4)^2)) at ht
  rw [he, show (2:ℝ)*(1/4)^2 = 1/8 by norm_num] at ht
  exact ht

end
end PersymmetricExtremals.Finite.CosineModel
