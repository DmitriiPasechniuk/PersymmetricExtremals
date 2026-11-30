import PersymmetricExtremals.Jacobi.AppendixNodeWeightSums
import PersymmetricExtremals.Jacobi.AppendixJacobiDerivativeRates
import PersymmetricExtremals.Jacobi.OrderedReflection
import PersymmetricExtremals.Jacobi.AppendixCanonicalWeightEstimate

namespace PersymmetricExtremals

open Real Set Polynomial PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

variable {β : ℝ}

theorem appendix_weight_normalizer_bound (hβ : -1 < β) :
    ∃ D > (0:ℝ), ∀ n : ℕ,
      let S := articleNodes β hβ (n+1)
      let S₀ := shiftedNodes hβ n
      let w₀ := (spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).val
      let θ (j : Fin (n+1)) := S₀.gapRatio S j
      let W (j : Fin (n+1)) := w₀ j*θ j
      let cW := (∑ j, W j)⁻¹
      exp (-D)≤cW ∧ cW≤exp D ∧
      ∀ j : Fin (n+1), exp (-D)≤θ j ∧ θ j≤exp D ∧ w₀ j=W j/θ j := by
  obtain ⟨D,hD,hGap⟩ := appendix_gap_ratio_uniform hβ
  refine ⟨D,hD,?_⟩
  intro n
  dsimp only
  let S := articleNodes β hβ (n+1)
  let S₀ := shiftedNodes hβ n
  let w₀ := (spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).val
  let θ (j : Fin (n+1)) := S₀.gapRatio S j
  let W (j : Fin (n+1)) := w₀ j*θ j
  let Z := ∑ j, W j
  have hw₀ (j : Fin (n+1)) : 0<w₀ j :=
    (spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).property.1 j
  have hsum : (∑ j, w₀ j)=1 :=
    (spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).property.2
  have hθ (j : Fin (n+1)) : exp (-D)≤θ j ∧ θ j≤exp D := hGap n j
  have hLo : exp (-D)≤Z := by
    calc
      _ = exp (-D)*(∑ j, w₀ j) := by rw [hsum,mul_one]
      _ = ∑ j, exp (-D)*w₀ j := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _ => by
        change exp (-D)*w₀ j≤w₀ j*θ j
        rw [mul_comm (exp (-D))]
        exact mul_le_mul_of_nonneg_left (hθ j).1 (hw₀ j).le)
  have hHi : Z≤exp D := by
    calc
      _ ≤ ∑ j, exp D*w₀ j := Finset.sum_le_sum (fun j _ => by
        change w₀ j*θ j≤exp D*w₀ j
        rw [mul_comm (exp D)]
        exact mul_le_mul_of_nonneg_left (hθ j).2 (hw₀ j).le)
      _ = exp D*(∑ j, w₀ j) := (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [hsum,mul_one]
  have hZ : 0<Z := (exp_pos _).trans_le hLo
  have h₁ := inv_anti₀ hZ hHi
  have h₂ := inv_anti₀ (exp_pos (-D)) hLo
  rw [← exp_neg] at h₁
  rw [← exp_neg,neg_neg] at h₂
  refine ⟨h₁,h₂,?_⟩
  intro j
  refine ⟨(hθ j).1,(hθ j).2,?_⟩
  have hj : 0<θ j := (exp_pos _).trans_le (hθ j).1
  change w₀ j=(w₀ j*θ j)/θ j
  rw [mul_div_cancel_right₀ _ hj.ne']

end
end PersymmetricExtremals
