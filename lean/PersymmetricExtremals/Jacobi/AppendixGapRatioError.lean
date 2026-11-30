import PersymmetricExtremals.Jacobi.AppendixCanonicalWeightEstimate

namespace PersymmetricExtremals

open Real PersymmetricExtremals.Finite.CosineModel
noncomputable section

private theorem abs_exp_sub_one_control {x D : ℝ} (hD : 0≤D) (hx : x≤D) :
    |exp x-1|≤exp D*|x| := by
  by_cases h : 0≤x
  · have hE : 1≤exp x := one_le_exp h
    have hA := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
    have hEq : exp x*exp (-x)=1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    rw [hEq] at hA
    rw [abs_of_nonneg (sub_nonneg.mpr hE),abs_of_nonneg h]
    exact (by nlinarith only [hA] : exp x-1≤exp x*x).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) h)
  · have hx₀ : x≤0 := le_of_not_ge h
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr hx₀)),abs_of_nonpos hx₀]
    have h₁ : -(exp x-1)≤ -x := by linarith only [add_one_le_exp x]
    exact h₁.trans (le_mul_of_one_le_left (neg_nonneg.mpr hx₀) (one_le_exp hD))

/-- A.15 gives the error of the gap product, with its stronger far-end decay. -/
theorem appendix_gap_ratio_sub_one_far {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let F := (appendixFarIndex i:ℝ)
      |(shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i-1|≤C*log (2+F)/F^2 := by
  obtain ⟨A,hA,hA15⟩ := appendix_weight_log_sum_far_index hβ
  obtain ⟨D,hD,hUniform⟩ := appendix_gap_ratio_uniform hβ
  refine ⟨exp D*A,mul_pos (exp_pos _) hA,?_⟩
  intro n i
  let S₀ := shiftedNodes hβ n
  let S := articleNodes β hβ (n+1)
  let θ := S₀.gapRatio S i
  let F := (appendixFarIndex i:ℝ)
  obtain ⟨hLo,hUp⟩ := hUniform n i
  have hθ : 0<θ := (exp_pos _).trans_le hLo
  have hLog : log θ≤D := by
    apply exp_le_exp.mp
    rw [exp_log hθ]
    exact hUp
  have hExp := abs_exp_sub_one_control hD.le hLog
  rw [exp_log hθ] at hExp
  change |θ-1|≤(exp D*A)*log (2+F)/F^2
  calc
    _ ≤ exp D*|log θ| := hExp
    _ ≤ exp D*(A*log (2+F)/F^2) :=
      mul_le_mul_of_nonneg_left (hA15 n i) (exp_pos _).le
    _ = _ := by ring

end
end PersymmetricExtremals
