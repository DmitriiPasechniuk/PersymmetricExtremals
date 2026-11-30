import PersymmetricExtremals.Finite.CosineLegendreGroundResidualSum
import PersymmetricExtremals.Finite.CosineLegendreEdgeResidual
import PersymmetricExtremals.Finite.CosineLegendreEdgeSum

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ}

theorem legendreEdgeResidual_sum (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let h := legendreStep β n
      let v := legendreShift β
      let t := legendreNode β n i
      let ℓ := legendreLog t
      t ≤ π/2 →
      (2*sin (v*h))*(∑ m : Fin n, |legendreEdgeResidual hβ i m| *
        |legendreSample β n i m.succ-legendreSample β n i m.castSucc|) ≤
        h*C*(ℓ^2*h^2+1/((i.val:ℝ)+1)^2) := by
  obtain ⟨B,hB,hB'⟩ := legendreEdge_sum_bound hβ
  let v := legendreShift β
  let A := max ((v-1/2)^2) (1/24)
  let C := A*B
  have hA : 0 < A := (by norm_num : (0:ℝ)<1/24).trans_le (le_max_right _ _)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n i
  dsimp only
  intro hi
  let t := legendreNode β n i
  let h := legendreStep β n
  let ℓ := legendreLog t
  let s₀ := sin (v*h)
  let d (m : Fin n) := legendreSample β n i m.succ-legendreSample β n i m.castSucc
  let f := legendreEdgeResidual hβ i
  have hh := legendreStep_pos hβ n
  have hpart (m : Fin n) :
      (2*s₀)*(|f m| *|d m|) ≤ h*A*h^3*legendreEdgeSummand β n i m := by
    let z := sin (legendreEdge β n m)
    let M₁ := legendreEdgeMaximum β n i m 1
    let M₃ := legendreEdgeMaximum β n i m 3
    let W := legendreEdgeWeightSecondMax β n i m
    have hx := legendreEdge_between hβ m
    have hz : 0 < z := sin_pos_of_pos_of_lt_pi ((legendreNode_mem hβ m.castSucc).1.trans hx.1)
      (hx.2.trans (legendreNode_mem hβ m.succ).2)
    have h₁ : 0 ≤ M₁ := by
      change 0 ≤ legendreEdgeMaximum β n i m 1
      obtain ⟨_,_,e⟩ := (legendreEdgeMaximum_spec hβ i m (j := 1) (by norm_num) (by norm_num)).1
      rw [e]
      exact abs_nonneg _
    have h₃ : 0 ≤ M₃ := by
      change 0 ≤ legendreEdgeMaximum β n i m 3
      obtain ⟨_,_,e⟩ := (legendreEdgeMaximum_spec hβ i m (j := 3) (by norm_num) (by norm_num)).1
      rw [e]
      exact abs_nonneg _
    have hW : 0 ≤ W := by
      change 0 ≤ legendreEdgeWeightSecondMax β n i m
      obtain ⟨_,_,e⟩ := (legendreEdgeWeightSecondMax_spec hβ i m).1
      rw [e]
      exact abs_nonneg _
    have hs : 0 < s₀ := by
      have ht := legendreNode_mem hβ (0 : Fin (n+1))
      rw [show legendreNode β n (0 : Fin (n+1)) = v*h by simp [legendreNode,v,h]] at ht
      exact sin_pos_of_pos_of_lt_pi ht.1 ht.2
    let F := (v-1/2)^2*h^3*M₁/z+(h^3/24)*z*M₃
    have hF : 0 ≤ F := by dsimp [F]; positivity
    have hf : (2*s₀)*|f m| ≤ F := legendreEdgeResidual_bound hβ i m
    have hd : |d m| ≤ h*M₁ := legendreEdge_delta_bound hβ i m
    have hA₁ : (v-1/2)^2 ≤ A := le_max_left _ _
    have hA₂ : (1/24:ℝ) ≤ A := le_max_right _ _
    have hP₁ := mul_le_mul_of_nonneg_right hA₁ (show 0 ≤ h^4*(M₁^2/z) by positivity)
    have hP₂ := mul_le_mul_of_nonneg_right hA₂ (show 0 ≤ h^4*(z*M₁*M₃) by positivity)
    have hP₃ : 0 ≤ h^4*A*W := by positivity
    calc
      _ = ((2*s₀)*|f m|)*|d m| := by ring
      _ ≤ F*(h*M₁) := mul_le_mul hf hd (abs_nonneg _) hF
      _ = (v-1/2)^2*(h^4*(M₁^2/z))+(1/24)*(h^4*(z*M₁*M₃)) := by dsimp only [F]; ring
      _ ≤ _ := by
        change (v-1/2)^2*(h^4*(M₁^2/z))+(1/24)*(h^4*(z*M₁*M₃)) ≤
          h*A*h^3*(M₁^2/z+z*M₁*M₃+W)
        nlinarith only [hP₁,hP₂,hP₃]
  change (2*s₀)*(∑ m : Fin n, |f m| *|d m|) ≤ h*C*(ℓ^2*h^2+1/((i.val:ℝ)+1)^2)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ m : Fin n, h*A*h^3*legendreEdgeSummand β n i m :=
      Finset.sum_le_sum (fun m _ => hpart m)
    _ = (h*A)*(h^3*(∑ m : Fin n, legendreEdgeSummand β n i m)) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (h*A)*(B*(ℓ^2*h^2+1/((i.val:ℝ)+1)^2)) :=
      mul_le_mul_of_nonneg_left (hB' n i hi) (by positivity)
    _ = _ := by dsimp only [C]; ring

theorem legendreNetwork_residual_bound (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ i : Fin (n+1),
      let h := legendreStep β n
      let t := legendreNode β n i
      let ℓ := legendreLog t
      t ≤ π/2 →
      |networkQuadratic (betaModel hβ n) (betaGround hβ n) (legendreSample β n i) -
        legendreScale β n*kernel t t| ≤
        legendreScale β n*C*(ℓ*h^2*log ((n:ℝ)+1)+1/((i.val:ℝ)+1)^2) := by
  obtain ⟨A,hA,hA'⟩ := legendreGroundResidual_sum hβ
  obtain ⟨B,hB,hB'⟩ := legendreEdgeResidual_sum hβ
  obtain ⟨D,hD,hD'⟩ := legendreLog_node_bound hβ
  let C := A+B*D+B
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n hn i
  dsimp only
  intro hi
  let h := legendreStep β n
  let v := legendreShift β
  let s₀ := sin (v*h)
  let t := legendreNode β n i
  let ℓ := legendreLog t
  let T := log ((n:ℝ)+1)
  let u := 1/((i.val:ℝ)+1)^2
  let ψ := legendreSample β n i
  let r := legendreGroundResidual hβ i
  let f := legendreEdgeResidual hβ i
  let d (m : Fin n) := ψ m.succ-ψ m.castSucc
  have hh := legendreStep_pos hβ n
  have hs : 0 < 2*s₀ := by
    have hn := legendreNode_mem hβ (0 : Fin (n+1))
    rw [show legendreNode β n (0 : Fin (n+1)) = v*h by simp [legendreNode,v,h]] at hn
    exact mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi hn.1 hn.2)
  have ht := legendreNode_mem hβ i
  have hℓ : 0 ≤ ℓ := zero_le_one.trans (legendreLog_ge_one ht.1 ht.2.le)
  have hT : 0 ≤ T := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hcmp : ℓ^2*h^2 ≤ D*(ℓ*h^2*T) := by
    have hp := mul_le_mul_of_nonneg_left (hD' n hn i) (show 0 ≤ ℓ*h^2 by positivity)
    nlinarith only [hp]
  have heq := legendreNetwork_residual hβ i
  change networkQuadratic (betaModel hβ n) (betaGround hβ n) ψ -
    legendreScale β n*kernel t t = (∑ m, ψ m*r m)+(∑ m : Fin n,f m*d m) at heq
  rw [heq]
  change |(∑ m,ψ m*r m)+(∑ m : Fin n,f m*d m)| ≤ (h/(2*s₀))*C*(ℓ*h^2*T+u)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (le_div_iff₀ hs).mpr
  rw [mul_comm _ (2*s₀)]
  calc
    _ ≤ (2*s₀)*((∑ m,|ψ m| *|r m|)+(∑ m : Fin n,|f m| *|d m|)) := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simp_rw [← abs_mul]
        exact Finset.abs_sum_le_sum_abs _ _
      · simp_rw [← abs_mul]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ A*h^3*ℓ*T+h*B*(ℓ^2*h^2+u) := by
      rw [mul_add]
      exact add_le_add (hA' n hn i hi) (hB' n i hi)
    _ ≤ A*h^3*ℓ*T+h*B*(D*(ℓ*h^2*T)+u) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hcmp (show u ≤ u from le_rfl)) (by positivity))
    _ ≤ _ := by
      have h₁ : 0 ≤ (A+B*D)*h*u := by positivity
      have h₂ : 0 ≤ B*h*(ℓ*h^2*T) := by positivity
      dsimp only [C]
      nlinarith only [h₁,h₂]

end
end PersymmetricExtremals.Finite.CosineModel
