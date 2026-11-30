import PersymmetricExtremals.Finite.CosineVolterraStepBounds
import PersymmetricExtremals.Finite.CosineVolterraGrowth

namespace PersymmetricExtremals.Finite.CosineModel

open Real Chains
noncomputable section

variable {γ d : ℝ}

/-- The normalized comparison solution under the small-perturbation condition of Appendix A.4. -/
theorem cosine_volterra_small_perturbation (hγ : 0<γ) (hd : 0<d) :
    ∃ K > (0:ℝ), ∀ n : ℕ, ∀ m≤n, (m:ℝ)≤((n:ℝ)+1)/2+2 → ∀ z : ℂ, ∀ B : ℝ,
      let top : ℂ := topNode n γ d
      let p (j : ℕ) := complexModelValue n hγ hd j z
      let u (j : ℕ) := complexModelValue n hγ hd j top
      let q (j : ℕ) := p j/u j
      ‖z-top‖*((m:ℝ)+1)^2≤B →
      (∀ j≤m, ‖q j‖≤exp (K*B) ∧ ‖p j‖≤exp (K*B)*‖u j‖) ∧
      (∀ j<m, ‖q (j+1)-q j‖≤(K*B)*exp (K*B)/((j:ℝ)+1)) := by
  obtain ⟨K,hK,hStep⟩ := cosine_volterra_step_bound hγ hd
  refine ⟨K,hK,?_⟩
  intro n m hm hRange z B
  dsimp only
  intro hBudget
  let top : ℂ := topNode n γ d
  let p (j : ℕ) := complexModelValue n hγ hd j z
  let u (j : ℕ) := complexModelValue n hγ hd j top
  let q (j : ℕ) := p j/u j
  let δ := K*‖z-top‖
  have hδ : 0≤δ := by dsimp only [δ]; positivity
  have hq₀ : ‖q 0‖≤1 := by simp [q,p,u,complexModelValue]
  have hOne (l : ℕ) (hl : l<m) (R : ℝ) (hR : ∀ j≤l, ‖q j‖≤R) :
      ‖q (l+1)-q l‖≤δ*((l:ℝ)+1)*R := by
    have hL : (l:ℝ)+1≤m := by exact_mod_cast Nat.succ_le_of_lt hl
    exact hStep n l (hl.trans_le hm) (hL.trans hRange) z R hR
  have hMaj := volterra_normalized_exponential_bound q m hδ hq₀ hOne
  have hPower (j : ℕ) (hj : j≤m) : δ*((j:ℝ)+1)^2≤K*B := by
    have hj' : (j:ℝ)≤m := by exact_mod_cast hj
    calc
      _ ≤ δ*((m:ℝ)+1)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add hj' le_rfl) 2) hδ
      _ = K*(‖z-top‖*((m:ℝ)+1)^2) := by dsimp only [δ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBudget hK.le
  have hQ (j : ℕ) (hj : j≤m) : ‖q j‖≤exp (K*B) :=
    (hMaj j hj).trans (exp_le_exp.mpr (hPower j hj))
  constructor
  · intro j hj
    refine ⟨hQ j hj,?_⟩
    let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le (hj.trans hm)⟩
    have hU : u j=(ground n γ d hγ hd i:ℂ) := complexModelValue_top hγ hd i
    have hu : 0<‖u j‖ := by
      have h : 0<ground n γ d hγ hd i := groundState_pos (model n γ d hγ hd) (model_irreducible hγ hd) i
      rw [hU,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
      exact h
    have H := hQ j hj
    change ‖p j/u j‖≤exp (K*B) at H
    rw [norm_div] at H
    exact (div_le_iff₀ hu).mp H
  · intro j hj
    have hStep' := hOne j hj (exp (K*B)) (fun l hl => hQ l (hl.trans hj.le))
    have hp : 0<(j:ℝ)+1 := by positivity
    have hDiv : δ*((j:ℝ)+1)≤K*B/((j:ℝ)+1) := by
      apply (le_div_iff₀ hp).mpr
      simpa only [pow_two,mul_assoc] using hPower j hj.le
    change ‖q (j+1)-q j‖≤(K*B)*exp (K*B)/((j:ℝ)+1)
    calc
      _ ≤ δ*((j:ℝ)+1)*exp (K*B) := hStep'
      _ ≤ (K*B/((j:ℝ)+1))*exp (K*B) := mul_le_mul_of_nonneg_right hDiv (exp_pos _).le
      _ = _ := by rw [div_mul_eq_mul_div]

end
end PersymmetricExtremals.Finite.CosineModel
