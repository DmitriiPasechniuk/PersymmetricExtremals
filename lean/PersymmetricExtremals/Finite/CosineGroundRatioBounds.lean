import PersymmetricExtremals.Finite.CosineCoefficientLogExpansion
import PersymmetricExtremals.Finite.CosineExponential
import PersymmetricExtremals.Finite.CosineGround

namespace PersymmetricExtremals.Finite.CosineModel

open Real Chains
noncomputable section

variable {γ d : ℝ}

theorem cosine_bulk_ground_ratio_bounds (hγ : 0<γ) (hd : 0<d) :
    ∃ A > (0:ℝ), ∃ n₀ : ℕ,
      ∀ n≥n₀, ∀ j : Fin n, 1≤j.val → (j.val:ℝ)≤((n:ℝ)+1)/2+2 →
      let u := ground n γ d hγ hd
      |u j.succ/u j.castSucc-1|≤A/((j.val:ℝ)+1) := by
  obtain ⟨B,hB,n₁,hLog⟩ := cosine_coefficients_log_linear hγ hd
  obtain ⟨D,hD,n₂,hCorr⟩ := cosine_coefficient_correction_bounds hγ hd
  let K := 2*B+3*D
  have hK : 0<K := by dsimp only [K]; positivity
  refine ⟨2*exp K*K,by positivity,max n₁ n₂,?_⟩
  intro n hn j hm hRange
  dsimp only
  let m := j.val
  let u := ground n γ d hγ hd
  let v := u j.succ/u j.castSucc
  let b := PersymmetricExtremals.Finite.CosineModel.B n γ d m
  let c := C n γ d (m+1)
  let L := (log b-log c)/2
  let x := cosineCoefficientCorrection n γ d m
  let y := cosineCoefficientCorrection n γ d (m+1)
  have h₁ : n₁≤n := (le_max_left _ _).trans hn
  have h₂ : n₂≤n := (le_max_right _ _).trans hn
  have hm' : (1:ℝ)≤m := by exact_mod_cast hm
  have hm₀ : 0<(m:ℝ) := zero_lt_one.trans_le hm'
  have hm₁ : 0<(m:ℝ)+1 := by positivity
  have hM : (m:ℝ)+1≤((n:ℝ)+1)/2+3 := by linarith only [hRange]
  obtain ⟨hx,hxy⟩ := hCorr n h₂ m hm hRange
  have hB₁ : |log b-x| ≤ B/(m:ℝ)^2 := (hLog n h₁ m hm (hRange.trans (by linarith))).1
  have hC₁ : |log c+y| ≤ B/(m:ℝ)^2 := by
    calc
      _ ≤ B/((m:ℝ)+1)^2 := by
        simpa only [Nat.cast_succ] using
          (hLog n h₁ (m+1) (by omega) (by simpa only [Nat.cast_succ] using hM)).2
      _ ≤ _ := div_le_div_of_nonneg_left hB.le (sq_pos_of_pos hm₀)
        (pow_le_pow_left₀ hm₀.le (by linarith : (m:ℝ)≤(m:ℝ)+1) 2)
  have hLin : (m:ℝ)≤(m:ℝ)^2 := by nlinarith only [mul_nonneg hm₀.le (sub_nonneg.mpr hm')]
  have hB₂ : |log b-x|≤B/(m:ℝ) := hB₁.trans (div_le_div_of_nonneg_left hB.le hm₀ hLin)
  have hC₂ : |log c+y|≤B/(m:ℝ) := hC₁.trans (div_le_div_of_nonneg_left hB.le hm₀ hLin)
  have hxy' : |x-y|≤D/(m:ℝ) := hxy.trans (div_le_div_of_nonneg_left hD.le hm₀ hLin)
  have hL : |L|≤K/(m:ℝ) := by
    have H : |log b-log c|≤K/(m:ℝ) := by
      rw [show log b-log c=(log b-x)-(log c+y)+(x+x)-(x-y) by ring]
      calc
        _ ≤ |(log b-x)-(log c+y)+(x+x)|+|x-y| := abs_sub _ _
        _ ≤ |(log b-x)-(log c+y)|+|x+x|+|x-y| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |log b-x|+|log c+y|+(|x|+|x|)+|x-y| :=
          add_le_add (add_le_add (abs_sub _ _) (abs_add_le _ _)) le_rfl
        _ ≤ B/(m:ℝ)+B/(m:ℝ)+(D/(m:ℝ)+D/(m:ℝ))+D/(m:ℝ) :=
          add_le_add (add_le_add (add_le_add hB₂ hC₂) (add_le_add hx hx)) hxy'
        _ = _ := by dsimp only [K]; ring
    dsimp only [L]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans H
  have hLK : |L|≤K := hL.trans (div_le_self hK.le hm')
  have hv : 0<v := div_pos (groundState_pos _ _ _) (groundState_pos _ _ _)
  have hb : 0<b := B_pos hγ hd j.isLt
  have hc : 0<c := C_pos hγ hd (Nat.succ_pos _) j.isLt
  have hv₂ : v^2=b/c := by dsimp only [v]; rw [div_pow,ground_ratio hγ hd j]
  have hE₂ : exp L^2=b/c := by
    rw [← exp_nat_mul,show ((2:ℕ):ℝ)*L=log b-log c by push_cast; dsimp only [L]; ring,
      exp_sub,exp_log hb,exp_log hc]
  have hvE : v=exp L := (sq_eq_sq₀ hv.le (exp_pos _).le).mp (hv₂.trans hE₂.symm)
  have hh := exp_sub_exp_bound (y := 0) hLK (by simpa only [abs_zero] using hK.le)
  rw [exp_zero,sub_zero] at hh
  change |v-1|≤(2*exp K*K)/((m:ℝ)+1)
  rw [hvE]
  calc
    _ ≤ exp K*|L| := hh
    _ ≤ exp K*(K/(m:ℝ)) := mul_le_mul_of_nonneg_left hL (exp_pos _).le
    _ = (2*exp K*K)/(2*(m:ℝ)) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hm₁ (by linarith only [hm'])

end
end PersymmetricExtremals.Finite.CosineModel
