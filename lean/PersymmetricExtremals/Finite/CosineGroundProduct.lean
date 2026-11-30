import PersymmetricExtremals.Finite.CosineGround

namespace PersymmetricExtremals.Finite.CosineModel

open Chains
noncomputable section

variable {n : ℕ} {γ d : ℝ}

/-- The four-sine factor in the exact Perron-state product. -/
def groundSineFactor (n : ℕ) (γ d : ℝ) (j : ℕ) : ℝ :=
  let S := sine n γ d
  let v := center γ d
  S (j+γ+1/2)*S (j+2*v)/(S (j+1)*S (j+d+1/2))

theorem groundSineFactor_pos (hγ : 0<γ) (hd : 0<d) {j : ℕ} (hj : j<n) :
    0<groundSineFactor n γ d j := by
  have hj₁ : (j:ℝ)+1≤n := by exact_mod_cast Nat.succ_le_of_lt hj
  have hj₀ : 0≤(j:ℝ) := by positivity
  unfold groundSineFactor
  dsimp only
  refine div_pos (mul_pos (sine_pos hγ hd ?_ ?_) (sine_pos hγ hd ?_ ?_))
    (mul_pos (sine_pos hγ hd ?_ ?_) (sine_pos hγ hd ?_ ?_)) <;>
    (try dsimp only [center,size]) <;> linarith only [hγ,hd,hj₀,hj₁]

theorem ground_square_sine_product (hγ : 0<γ) (hd : 0<d) (m : Fin (n+1)) :
    let S := sine n γ d
    let v := center γ d
    (ground n γ d hγ hd m)^2 =
      (S (m+v)/S v)*(∏ j ∈ Finset.range m.val, groundSineFactor n γ d j) := by
  let S := sine n γ d
  let v := center γ d
  let g := ground n γ d hγ hd
  let F := groundSineFactor n γ d
  have hs (k : ℕ) (hk : k≤n) : 0<S ((k:ℝ)+v) := by
    have hk' : (k:ℝ)≤n := by exact_mod_cast hk
    have h₀ : 0≤(k:ℝ) := by positivity
    apply sine_pos hγ hd <;> dsimp only [v,center,size] <;> linarith only [hγ,hd,hk',h₀]
  have hv : 0<S v := by simpa only [Nat.cast_zero,zero_add] using hs 0 (Nat.zero_le _)
  have hProduct (k : ℕ) (hk : k<n+1) :
      (g ⟨k,hk⟩)^2=(S ((k:ℝ)+v)/S v)*(∏ j ∈ Finset.range k, F j) := by
    induction k with
    | zero =>
      have hg : g ⟨0,hk⟩=1 := groundState_first _ _
      rw [hg,Nat.cast_zero,zero_add,Finset.prod_range_zero,mul_one,div_self hv.ne',one_pow]
    | succ k ih =>
      let j : Fin n := ⟨k,by omega⟩
      have hg : 0<g ⟨k,by omega⟩ := groundState_pos _ _ j.castSucc
      have hr := ground_ratio hγ hd j
      rw [coefficient_ratio hγ hd j] at hr
      change (g ⟨k+1,hk⟩)^2/(g ⟨k,by omega⟩)^2 =
        S ((k:ℝ)+v+1)/S ((k:ℝ)+v)*F k at hr
      have H := (div_eq_iff (pow_ne_zero _ hg.ne')).mp hr
      rw [ih (by omega)] at H
      rw [Finset.prod_range_succ,show ((k.succ:ℕ):ℝ)+v=(k:ℝ)+v+1 by push_cast; ring]
      rw [H]
      field_simp [(hs k (by omega)).ne',hv.ne']
  exact hProduct m.val m.isLt

end
end PersymmetricExtremals.Finite.CosineModel
