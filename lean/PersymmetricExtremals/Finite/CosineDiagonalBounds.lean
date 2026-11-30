import PersymmetricExtremals.Finite.CosineCoefficientLogExpansion
import PersymmetricExtremals.Finite.CosineExponential

namespace PersymmetricExtremals.Finite.CosineModel

open Real
noncomputable section

variable {γ d : ℝ}

private theorem abs_cos_sub_one_quadratic (x : ℝ) : |cos x-1|≤x^2/2 := by
  have hId : cos x-1= -2*sin (x/2)^2 := by
    have h := congrArg cos (show x=2*(x/2) by ring)
    rw [h,cos_two_mul_eq_one_sub]
    ring
  rw [hId,abs_mul,show |(-2:ℝ)|=2 by norm_num,abs_of_nonneg (sq_nonneg (sin (x/2)))]
  calc
    _ ≤ 2*(x/2)^2 := by
      exact mul_le_mul_of_nonneg_left (sin_sq_le_sq (x := x/2)) (show (0:ℝ)≤2 by norm_num)
    _ = _ := by ring

/-- The comparison-chain diagonal has second-order decay. -/
theorem cosine_bulk_diagonal_bounds (hγ : 0<γ) (hd : 0<d) :
    ∃ A > (0:ℝ), ∃ n₀ : ℕ,
      ∀ n≥n₀, ∀ m : Fin (n+1), 1≤m.val → m.val<n → (m.val:ℝ)≤((n:ℝ)+1)/2+2 →
      |(model n γ d hγ hd).matrix m m|≤A/(m.val:ℝ)^2 := by
  obtain ⟨B₁,hB,n₁,hLog⟩ := cosine_coefficients_log_linear hγ hd
  obtain ⟨D,hD,n₂,hCorr⟩ := cosine_coefficient_correction_bounds hγ hd
  let K := B₁+D
  let A := (γ*π)^2/2+exp K*(B₁+D^2)
  have hK : 0<K := by dsimp only [K]; positivity
  refine ⟨A,by dsimp only [A]; positivity,max n₁ n₂,?_⟩
  intro n hn m hm hm' hRange
  let j := m.val
  let h := step n γ d
  let x := cosineCoefficientCorrection n γ d j
  let b := B n γ d j
  let c := C n γ d j
  have h₁ : n₁≤n := (le_max_left _ _).trans hn
  have h₂ : n₂≤n := (le_max_right _ _).trans hn
  have hj : (1:ℝ)≤j := by exact_mod_cast hm
  have hj₀ : 0<(j:ℝ) := zero_lt_one.trans_le hj
  have hJ : (1:ℝ)≤(j:ℝ)^2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hj 2
  have hb : 0<b := B_pos hγ hd hm'
  have hc : 0<c := C_pos hγ hd (by omega) (Nat.le_of_lt hm')
  obtain ⟨hBLog,hCLog⟩ := hLog n h₁ j hm (hRange.trans (by linarith))
  have hx : |x|≤D/(j:ℝ) := (hCorr n h₂ j hm hRange).1
  have hx₀ : |x|≤D := hx.trans (div_le_self hD.le hj)
  have hx₁ : |x|≤K := hx₀.trans (by dsimp only [K]; linarith only [hB])
  have hLogB : |log b|≤K := by
    rw [show log b=(log b-x)+x by ring]
    exact (abs_add_le _ _).trans (add_le_add (hBLog.trans (div_le_self hB.le hJ)) hx₀)
  have hLogC : |log c|≤K := by
    have H := abs_add_le (log c+x) (-x)
    rw [abs_neg] at H
    rw [show log c=(log c+x)+(-x) by ring]
    exact H.trans (add_le_add (hCLog.trans (div_le_self hB.le hJ)) hx₀)
  have hBExp : |b-exp x|≤exp K*(B₁/(j:ℝ)^2) := by
    have H := exp_sub_exp_bound hLogB hx₁
    rw [exp_log hb] at H
    exact H.trans (mul_le_mul_of_nonneg_left hBLog (exp_pos _).le)
  have hCExp : |c-exp (-x)|≤exp K*(B₁/(j:ℝ)^2) := by
    have H := exp_sub_exp_bound (y := -x) hLogC (by simpa only [abs_neg] using hx₁)
    rw [exp_log hc,sub_neg_eq_add] at H
    exact H.trans (mul_le_mul_of_nonneg_left hCLog (exp_pos _).le)
  have hMean : |(b+c)/2-cosh x|≤exp K*(B₁/(j:ℝ)^2) := by
    rw [cosh_eq,← sub_div,show b+c-(exp x+exp (-x))=(b-exp x)+(c-exp (-x)) by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (|b-exp x|+|c-exp (-x)|)/2 := div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _ ≤ (exp K*(B₁/(j:ℝ)^2)+exp K*(B₁/(j:ℝ)^2))/2 :=
        div_le_div_of_nonneg_right (add_le_add hBExp hCExp) (by norm_num)
      _ = _ := by ring
  have hHyper : |cosh x-1|≤exp K*(D^2/(j:ℝ)^2) := by
    refine (cosh_quadratic_remainder hx₁).trans ?_
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [← div_pow,← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hStep : 0<h := step_pos hγ hd
  have hsize : (j:ℝ)≤size n γ d := by
    have h : (j:ℝ)≤n := by exact_mod_cast Nat.le_of_lt hm'
    unfold size
    linarith only [h,hγ,hd]
  have hAng : γ*h≤(γ*π)/(j:ℝ) := by
    change γ*(π/size n γ d)≤_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hj₀ hsize
  have hCos : |cos (γ*h)-1|≤((γ*π)^2/2)/(j:ℝ)^2 := by
    calc
      _ ≤ (γ*h)^2/2 := abs_cos_sub_one_quadratic _
      _ ≤ (((γ*π)/(j:ℝ))^2)/2 := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hγ.le hStep.le) hAng 2) (by norm_num)
      _ = _ := by rw [div_pow]; ring
  rw [model_diagonal hγ hd m]
  change |cos (γ*h)-(b+c)/2|≤A/(j:ℝ)^2
  rw [show cos (γ*h)-(b+c)/2=(cos (γ*h)-1)-(cosh x-1)-((b+c)/2-cosh x) by ring]
  calc
    _ ≤ |cos (γ*h)-1|+|cosh x-1|+|(b+c)/2-cosh x| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ ((γ*π)^2/2)/(j:ℝ)^2+exp K*(D^2/(j:ℝ)^2)+exp K*(B₁/(j:ℝ)^2) :=
      add_le_add (add_le_add hCos hHyper) hMean
    _ = _ := by dsimp only [A]; ring

end
end PersymmetricExtremals.Finite.CosineModel
