import PersymmetricExtremals.Finite.CosineLegendreVariational
import PersymmetricExtremals.Finite.CosineLegendreEdgeEnergy
import PersymmetricExtremals.Finite.CosineLegendreGroundEnergy
import PersymmetricExtremals.Finite.CosineLegendreEnergySums
import PersymmetricExtremals.Finite.CosineLegendreEdgeSum
import PersymmetricExtremals.Finite.CosineLegendreEndpointSum

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

private theorem legendreEdgeMaximum_nonneg (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) : 0 ≤ legendreEdgeMaximum β n i m j := by
  obtain ⟨_,_,he⟩ := (legendreEdgeMaximum_spec hβ i m hj hj').1
  rw [he]
  exact abs_nonneg _

theorem legendreEdgeFlow_total_charge (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let t := legendreNode β n i
      let h := legendreStep β n
      let ℓ := legendreLog t
      t ≤ π/2 →
      legendreScale β n*(∑ m : Fin n, (legendreEdgeFlow β n i m)^2/
        edgeConductance (betaModel hβ n) (betaGround hβ n) m) ≤
      (∫ s in 0..π, kernelGradientEnergy t s)+C*(ℓ^2*h^2+1/((i.val:ℝ)+1)^2) := by
  obtain ⟨A,hA,hA'⟩ := legendreEdgeFlow_scaled_charge hβ
  obtain ⟨B,hB,hB'⟩ := legendreEdge_sum_bound hβ
  let v := legendreShift β
  let D := max (1/24) (A*(v-1/2)^2)
  let C := D*B
  have hD : 0 < D := (by norm_num : (0:ℝ)<1/24).trans_le (le_max_left _ _)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n i
  dsimp only
  intro hi
  let t := legendreNode β n i
  let ℓ := legendreLog t
  let h := legendreStep β n
  let k := legendreScale β n
  let E (m : Fin n) :=
    ∫ s in legendreNode β n m.castSucc..legendreNode β n m.succ,
      sin s*(deriv (legendreEdgeBranch β n i m) s)^2
  have hh := legendreStep_pos hβ n
  have hpart (m : Fin n) :
      k*(legendreEdgeFlow β n i m)^2/edgeConductance (betaModel hβ n) (betaGround hβ n) m ≤
        E m+(D*h^3)*legendreEdgeSummand β n i m := by
    let z := sin (legendreEdge β n m)
    let M₁ := legendreEdgeMaximum β n i m 1
    let M₃ := legendreEdgeMaximum β n i m 3
    let W := legendreEdgeWeightSecondMax β n i m
    have hx := legendreEdge_between hβ m
    have hz : 0 < z := sin_pos_of_pos_of_lt_pi ((legendreNode_mem hβ m.castSucc).1.trans hx.1)
      (hx.2.trans (legendreNode_mem hβ m.succ).2)
    have h₁ : 0 ≤ M₁ := legendreEdgeMaximum_nonneg hβ i m (by norm_num) (by norm_num)
    have h₃ : 0 ≤ M₃ := legendreEdgeMaximum_nonneg hβ i m (by norm_num) (by norm_num)
    have hW : 0 ≤ W := by
      change 0 ≤ legendreEdgeWeightSecondMax β n i m
      obtain ⟨_,_,he⟩ := (legendreEdgeWeightSecondMax_spec hβ i m).1
      rw [he]
      exact abs_nonneg _
    have hK₁ : 1/24 ≤ D := le_max_left _ _
    have hK₂ : A*(v-1/2)^2 ≤ D := le_max_right _ _
    refine (hA' n i m).2.trans ?_
    have hc₁ : h^3*W/24 ≤ (D*h^3)*W := by
      calc
        _ = (1/24)*(h^3*W) := by ring
        _ ≤ D*(h^3*W) := mul_le_mul_of_nonneg_right hK₁ (by positivity)
        _ = _ := by ring
    have hc₂ : A*(v-1/2)^2*h^3*M₁^2/z ≤ (D*h^3)*(M₁^2/z) := by
      calc
        _ = (A*(v-1/2)^2)*(h^3*(M₁^2/z)) := by ring
        _ ≤ D*(h^3*(M₁^2/z)) := mul_le_mul_of_nonneg_right hK₂ (by positivity)
        _ = _ := by ring
    have hc₃ : 0 ≤ (D*h^3)*(z*M₁*M₃) := by positivity
    change E m+h^3*W/24+A*(v-1/2)^2*h^3*M₁^2/z ≤
      E m+(D*h^3)*(M₁^2/z+z*M₁*M₃+W)
    nlinarith only [hc₁,hc₂,hc₃]
  rw [Finset.mul_sum]
  simp_rw [← mul_div_assoc]
  calc
    _ ≤ ∑ m : Fin n, (E m+(D*h^3)*legendreEdgeSummand β n i m) :=
      Finset.sum_le_sum (fun m _ => hpart m)
    _ = (∑ m : Fin n, E m)+D*(h^3*(∑ m : Fin n, legendreEdgeSummand β n i m)) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      ring
    _ ≤ (∫ s in 0..π, kernelGradientEnergy t s)+D*(B*(ℓ^2*h^2+1/((i.val:ℝ)+1)^2)) :=
      add_le_add (legendreEdge_gradient_integral_le hβ i)
        (mul_le_mul_of_nonneg_left (hB' n i hi) hD.le)
    _ = _ := by dsimp only [C]; ring

theorem legendreGroundFlow_total_charge (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ i : Fin (n+1),
      let t := legendreNode β n i
      let h := legendreStep β n
      let ℓ := legendreLog t
      t ≤ π/2 →
      legendreScale β n*(∑ m, (legendreGroundFlow β n i m)^2/
        groundConductance (betaModel hβ n) (betaGround hβ n) m) ≤
      (∫ s in 0..π, kernelPotentialEnergy t s)+C*ℓ^2*h^2 := by
  obtain ⟨A,hA,hA'⟩ := legendreGround_endpoint_charge hβ
  refine ⟨2*A,by positivity,?_⟩
  intro n hn i
  dsimp only
  intro hi
  let k := legendreScale β n
  let h := legendreStep β n
  let t := legendreNode β n i
  let ℓ := legendreLog t
  let E (m : Fin (n+1)) := (1/4)*∫ s in legendreCell β n m, sin s*(kernel s t)^2
  let V := A*h^2*ℓ^2
  have hE (m : Fin (n+1)) : 0 ≤ E m := by
    dsimp only [E]
    apply mul_nonneg (by norm_num)
    apply setIntegral_nonneg (show MeasurableSet (legendreCell β n m) from measurableSet_Icc)
    intro s hs
    have h := legendreBoundary_outerBounds hβ m
    exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (h.1.trans hs.1) (hs.2.trans h.2)) (sq_nonneg _)
  have hpart (m : Fin (n+1)) :
      k*(legendreGroundFlow β n i m)^2/groundConductance (betaModel hβ n) (betaGround hβ n) m ≤
        E m+(if m=0 ∨ m=Fin.last n then V else 0) := by
    by_cases hm : m=0 ∨ m=Fin.last n
    · rw [ite_eq_left hm]
      exact (hA' n hn i hi m hm).trans (le_add_of_nonneg_left (hE m))
    · rw [ite_eq_right hm,add_zero]
      have h₀ : 0 < m.val := by
        by_contra! h
        have hv : m.val=0 := by omega
        exact hm (Or.inl (Fin.ext hv))
      have hm' : m.val < n := by
        by_contra! h
        exact hm (Or.inr (Fin.ext (by have := m.isLt; simp; omega)))
      exact legendreGround_interior_charge hβ i m h₀ hm'
  rw [Finset.mul_sum]
  simp_rw [← mul_div_assoc]
  calc
    _ ≤ ∑ m : Fin (n+1), (E m+(if m=0 ∨ m=Fin.last n then V else 0)) :=
      Finset.sum_le_sum (fun m _ => hpart m)
    _ = _ := by
      rw [Finset.sum_add_distrib,legendreEndpoint_indicator_sum hn V]
      change (∑ m : Fin (n+1), (1/4)*∫ s in legendreCell β n m, sin s*(kernel s t)^2)+2*V = _
      rw [legendreCell_potential_integral_sum hβ i]
      dsimp only [V]
      ring

theorem legendreResistance_upper (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ i : Fin (n+1),
      let t := legendreNode β n i
      let h := legendreStep β n
      let ℓ := legendreLog t
      t ≤ π/2 →
        (betaModel hβ n).green i i/(betaGround hβ n i)^2 ≤
          (kernel t t+C*(ℓ^2*h^2+1/((i.val:ℝ)+1)^2))/legendreScale β n := by
  obtain ⟨A,hA,hA'⟩ := legendreEdgeFlow_total_charge hβ
  obtain ⟨B,hB,hB'⟩ := legendreGroundFlow_total_charge hβ
  refine ⟨A+B,by positivity,?_⟩
  intro n hn i
  dsimp only
  intro hi
  let t := legendreNode β n i
  let ℓ := legendreLog t
  let h := legendreStep β n
  let k := legendreScale β n
  have hk := legendreScale_pos hβ n
  have hU := legendreFlow_upper hβ i
  refine hU.trans ((le_div_iff₀ hk).mpr ?_)
  rw [mul_comm _ k,mul_add]
  have he := add_le_add (hA' n i hi) (hB' n hn i hi)
  have hEq := (kernel_energy_parts (legendreNode_mem hβ i)).2.2
  have hp : 0 ≤ B*(1/((i.val:ℝ)+1)^2) := by positivity
  linarith only [he,hEq,hp,show (A+B)*(ℓ^2*h^2+1/((i.val:ℝ)+1)^2) =
    A*(ℓ^2*h^2+1/((i.val:ℝ)+1)^2)+B*ℓ^2*h^2+B*(1/((i.val:ℝ)+1)^2) by ring]

end
end PersymmetricExtremals.Finite.CosineModel
