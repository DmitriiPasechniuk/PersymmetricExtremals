import PersymmetricExtremals.Finite.CosineCoefficientLogExpansion
import PersymmetricExtremals.Finite.CosineExponential

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

variable {γ d : ℝ}

/-- Uniform lower and second-order bounds on the interior couplings. -/
theorem cosine_bulk_coupling_bounds (hγ : 0<γ) (hd : 0<d) :
    ∃ c A : ℝ, 0<c ∧ 0<A ∧ ∃ n₀ : ℕ,
      ∀ n≥n₀, ∀ m : Fin n, 1≤m.val → (m.val:ℝ)≤((n:ℝ)+1)/2+2 →
      let a := (model n γ d hγ hd).matrix m.castSucc m.succ
      c≤a ∧ |a-1/2|≤A/(m.val:ℝ)^2 := by
  obtain ⟨B,hB,n₁,hLog⟩ := cosine_coefficients_log_linear hγ hd
  obtain ⟨D,hD,n₂,hCorr⟩ := cosine_coefficient_correction_bounds hγ hd
  let K := 2*B+D
  have hK : 0<K := by dsimp only [K]; positivity
  refine ⟨exp (-K)/2,exp K*K/2,by positivity,by positivity,max n₁ n₂,?_⟩
  intro n hn m hm hRange
  dsimp only
  let j := m.val
  let x := cosineCoefficientCorrection n γ d j
  let y := cosineCoefficientCorrection n γ d (j+1)
  let B₀ := PersymmetricExtremals.Finite.CosineModel.B n γ d j
  let C₁ := C n γ d (j+1)
  let z := (log B₀+log C₁)/2
  have h₁ : n₁≤n := (le_max_left _ _).trans hn
  have h₂ : n₂≤n := (le_max_right _ _).trans hn
  have hj : (1:ℝ)≤j := by exact_mod_cast hm
  have hj₁ : (j:ℝ)+1≤((n:ℝ)+1)/2+3 := by linarith only [hRange]
  have hlogB : |log B₀-x|≤B/(j:ℝ)^2 :=
    (hLog n h₁ j hm (hRange.trans (by linarith))).1
  have hlogC : |log C₁+y|≤B/(j:ℝ)^2 := by
    calc
      _ ≤ B/((j:ℝ)+1)^2 := by
        simpa only [Nat.cast_succ] using
          (hLog n h₁ (j+1) (by omega) (by simpa only [Nat.cast_succ] using hj₁)).2
      _ ≤ _ := div_le_div_of_nonneg_left hB.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith : (j:ℝ)≤(j:ℝ)+1) 2)
  have hxy : |x-y|≤D/(j:ℝ)^2 := (hCorr n h₂ j hm hRange).2
  have hNum : |log B₀+log C₁|≤K/(j:ℝ)^2 := by
    rw [show log B₀+log C₁=(log B₀-x)+(log C₁+y)+(x-y) by ring]
    calc
      _ ≤ |log B₀-x|+|log C₁+y|+|x-y| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ B/(j:ℝ)^2+B/(j:ℝ)^2+D/(j:ℝ)^2 := add_le_add (add_le_add hlogB hlogC) hxy
      _ = _ := by dsimp only [K]; ring
  have hz : |z|≤K/(j:ℝ)^2 := by
    dsimp only [z]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans hNum
  have hz' : |z|≤K := by
    have hp : (1:ℝ)≤(j:ℝ)^2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hj 2
    exact hz.trans (div_le_self hK.le hp)
  have hB₀ : 0<B₀ := B_pos hγ hd m.isLt
  have hC₁ : 0<C₁ := C_pos hγ hd (Nat.succ_pos _) m.isLt
  have hSqrt : sqrt (B₀*C₁)=exp z := by
    apply (sqrt_eq_iff_eq_sq (mul_pos hB₀ hC₁).le (exp_pos _).le).mpr
    rw [← exp_nat_mul,show ((2:ℕ):ℝ)*z=log B₀+log C₁ by push_cast; dsimp only [z]; ring,
      exp_add,exp_log hB₀,exp_log hC₁]
  rw [model_upper hγ hd m]
  change exp (-K)/2≤sqrt (B₀*C₁)/2 ∧ |sqrt (B₀*C₁)/2-1/2|≤(exp K*K/2)/(j:ℝ)^2
  rw [hSqrt]
  constructor
  · exact div_le_div_of_nonneg_right (exp_le_exp.mpr (abs_le.mp hz').1) (by norm_num)
  · rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have H := exp_sub_exp_bound (y := 0) hz' (by simpa only [abs_zero] using hK.le)
    rw [exp_zero,sub_zero] at H
    calc
      _ ≤ (exp K*|z|)/2 := div_le_div_of_nonneg_right H (by norm_num)
      _ ≤ (exp K*(K/(j:ℝ)^2))/2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz (exp_pos _).le) (by norm_num)
      _ = _ := by ring

end
end PersymmetricExtremals.Finite.CosineModel
