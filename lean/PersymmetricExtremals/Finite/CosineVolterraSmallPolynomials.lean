import PersymmetricExtremals.Finite.CosineVolterraSmallPerturbation

namespace PersymmetricExtremals.Finite.CosineModel

open Real Chains
noncomputable section

variable {γ d : ℝ}

/-- Polynomial values and adjacent differences in the small-perturbation regime. -/
theorem cosine_volterra_small_polynomials (hγ : 0<γ) (hd : 0<d) :
    ∀ B : ℝ, ∃ C > (0:ℝ), ∀ n : ℕ, ∀ m≤n, (m:ℝ)≤((n:ℝ)+1)/2+2 → ∀ z : ℂ,
      let top : ℂ := topNode n γ d
      let p (j : ℕ) := complexModelValue n hγ hd j z
      let u (j : ℕ) := complexModelValue n hγ hd j top
      ‖z-top‖*((m:ℝ)+1)^2≤B →
      (∀ j≤m, ‖p j‖≤C*‖u j‖) ∧
      (∀ j<m, ‖p (j+1)-p j‖≤C*((j:ℝ)+1)^(γ-1)) := by
  obtain ⟨K,hK,hPerturb⟩ := cosine_volterra_small_perturbation hγ hd
  obtain ⟨G,hG,hGround,hRatio⟩ := cosine_uniform_ground hγ hd
  intro B
  let e := exp (K*B)
  let C₀ := e*(G*2^γ*(K*B)+G^2)
  let C := max e C₀
  have he : 0<e := exp_pos _
  have hC : 0<C := he.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro n m hm hRange z
  dsimp only
  intro hBudget
  let top : ℂ := topNode n γ d
  let p (j : ℕ) := complexModelValue n hγ hd j z
  let u (j : ℕ) := complexModelValue n hγ hd j top
  let q (j : ℕ) := p j/u j
  let v (j : ℕ) := (u j).re
  have hB : 0≤B := (by positivity : 0≤‖z-top‖*((m:ℝ)+1)^2).trans hBudget
  obtain ⟨hVals,hDiff⟩ := hPerturb n m hm hRange z B hBudget
  have hU (j : ℕ) (hj : j≤m) : u j=(ground n γ d hγ hd ⟨j,Nat.lt_succ_of_le (hj.trans hm)⟩:ℂ) :=
    complexModelValue_top hγ hd (⟨j,Nat.lt_succ_of_le (hj.trans hm)⟩ : Fin (n+1))
  have hV (j : ℕ) (hj : j≤m) : v j=ground n γ d hγ hd ⟨j,Nat.lt_succ_of_le (hj.trans hm)⟩ := by
    dsimp only [v]
    rw [hU j hj,Complex.ofReal_re]
  have hv (j : ℕ) (hj : j≤m) : 0<v j := by
    rw [hV j hj]
    exact groundState_pos (model n γ d hγ hd) (model_irreducible hγ hd) _
  have hUV (j : ℕ) (hj : j≤m) : u j=(v j:ℂ) := by rw [hU j hj,hV j hj]
  have hNormU (j : ℕ) (hj : j≤m) : ‖u j‖=v j := by
    rw [hUV j hj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hv j hj)]
  have hP (j : ℕ) (hj : j≤m) : p j=q j*u j := by
    have h : u j≠0 := by rw [hUV j hj]; exact_mod_cast (hv j hj).ne'
    exact (div_mul_cancel₀ _ h).symm
  refine ⟨?_,?_⟩
  · intro j hj
    exact (hVals j hj).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro j hj
    let r := (j:ℝ)+1
    have hr : 0<r := by dsimp only [r]; positivity
    have hj₀ : j≤m := hj.le
    have hj₁ : j+1≤m := Nat.succ_le_of_lt hj
    have hJ : j<n := hj.trans_le hm
    let i : Fin n := ⟨j,hJ⟩
    have hRange' (l : ℕ) (hl : l≤m) : (l:ℝ)≤((n:ℝ)+1)/2+2 := by
      have H : (l:ℝ)≤m := by exact_mod_cast hl
      exact H.trans hRange
    have hV₀ : v j≤G*r^γ := by
      rw [hV j hj₀]
      exact (hGround n _ (hRange' j hj₀)).2
    have hV₁ : v (j+1)≤G*2^γ*r^γ := by
      have hBase : (((j+1:ℕ):ℝ)+1)≤2*r := by
        dsimp only [r]
        push_cast
        linarith only [Nat.cast_nonneg (α := ℝ) j]
      have hExp := rpow_le_rpow (by positivity) hBase hγ.le
      rw [mul_rpow (by norm_num : (0:ℝ)≤2) hr.le] at hExp
      rw [hV (j+1) hj₁]
      exact (hGround n _ (hRange' (j+1) hj₁)).2.trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hExp hG.le)
    have hVR : |v (j+1)/v j-1|≤G/r := by
      rw [hV (j+1) hj₁,hV j hj₀]
      exact hRatio n i (hRange' j hj₀)
    have hrPow : r^γ/r=r^(γ-1) := by rw [rpow_sub hr,rpow_one]
    have hUD : ‖u (j+1)-u j‖≤G^2*r^(γ-1) := by
      rw [hUV (j+1) hj₁,hUV j hj₀,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        show v (j+1)-v j=(v (j+1)/v j-1)*v j by
          rw [sub_mul,div_mul_cancel₀ _ (hv j hj₀).ne',one_mul],abs_mul,abs_of_pos (hv j hj₀)]
      calc
        _ ≤ (G/r)*(G*r^γ) := mul_le_mul hVR hV₀ (hv j hj₀).le (by positivity)
        _ = _ := by rw [← hrPow]; ring
    have hQ₁ : ‖q (j+1)-q j‖≤K*B*e/r := hDiff j hj
    have hFirst : ‖(q (j+1)-q j)*u (j+1)‖≤e*(G*2^γ*(K*B))*r^(γ-1) := by
      rw [norm_mul,hNormU (j+1) hj₁]
      calc
        _ ≤ (K*B*e/r)*(G*2^γ*r^γ) := mul_le_mul hQ₁ hV₁ (hv _ hj₁).le (by positivity)
        _ = _ := by rw [← hrPow]; ring
    have hSecond : ‖q j*(u (j+1)-u j)‖≤e*G^2*r^(γ-1) := by
      rw [norm_mul,mul_assoc]
      exact mul_le_mul (hVals j hj₀).1 hUD (norm_nonneg _) he.le
    change ‖p (j+1)-p j‖≤C*r^(γ-1)
    rw [hP (j+1) hj₁,hP j hj₀,show q (j+1)*u (j+1)-q j*u j=
      (q (j+1)-q j)*u (j+1)+q j*(u (j+1)-u j) by ring]
    calc
      _ ≤ ‖(q (j+1)-q j)*u (j+1)‖+‖q j*(u (j+1)-u j)‖ := norm_add_le _ _
      _ ≤ e*(G*2^γ*(K*B))*r^(γ-1)+e*G^2*r^(γ-1) := add_le_add hFirst hSecond
      _ = C₀*r^(γ-1) := by dsimp only [C₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hr.le _)

end
end PersymmetricExtremals.Finite.CosineModel
