import PersymmetricExtremals.Jacobi.AppendixAngularWeightDoubling
import PersymmetricExtremals.Jacobi.AppendixNodeResidual

namespace PersymmetricExtremals

open Real Set Polynomial MeasureTheory PersymmetricExtremals.Finite.CosineModel
noncomputable section

theorem appendix_angular_average_periodic (a b : ℝ) (j : ℕ) :
    Function.Periodic (appendixAngularAverage a b j) (2*π) := by
  intro t
  let δ := 1/(j:ℝ)
  let T := 2*π
  let w := appendixAngularWeight a b
  change (j:ℝ)*(∫ x in (t+T)-δ..(t+T)+δ, w x)=
    (j:ℝ)*(∫ x in t-δ..t+δ, w x)
  have H := intervalIntegral.integral_comp_add_right (f := w) (a := t-δ) (b := t+δ) T
  simp_rw [show ∀ x, w (x+T)=w x from appendix_angular_weight_periodic a b] at H
  rw [show t-δ+T=(t+T)-δ by ring,show t+δ+T=(t+T)+δ by ring] at H
  rw [← H]

theorem appendix_absolute_power_window {a : ℝ} (ha : -1<a) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ t δ : ℝ, 0<δ →
      c*δ*(|t|+δ)^a≤(∫ x in t-δ..t+δ, |x|^a) ∧
      (∫ x in t-δ..t+δ, |x|^a)≤C*δ*(|t|+δ)^a := by
  obtain ⟨c,C,hc,hC,hP⟩ := appendix_power_window_comparison ha
  refine ⟨c,C,hc,hC,?_⟩
  intro t δ hδ
  have hEq : (∫ x in t-δ..t+δ, |x|^a)=∫ x in |t|-δ..|t|+δ, |x|^a := by
    by_cases ht : 0≤t
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos (le_of_not_ge ht)]
      have H := intervalIntegral.integral_comp_neg (f := fun x : ℝ => |x|^a) (a := t-δ) (b := t+δ)
      rw [show -(t+δ)=-t-δ by ring,show -(t-δ)=-t+δ by ring] at H
      simpa only [abs_neg] using H
  rw [hEq]
  exact hP |t| δ (abs_nonneg _) hδ

theorem appendix_sampling_model_values {β : ℝ} (hβ : -1<β) {n : ℕ}
    (f : ℝ[X]) (i : Fin (n+1)) :
    f.eval ((1-epsilon β n)*cos (modelAngle β i)+epsilon β n)=
      f.eval ((shiftedNodes hβ n).value i) := by
  rw [appendix_shiftedNodes_value_cos hβ i]

end
end PersymmetricExtremals
