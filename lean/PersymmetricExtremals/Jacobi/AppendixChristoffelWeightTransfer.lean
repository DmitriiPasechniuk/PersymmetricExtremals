import PersymmetricExtremals.Finite.ChristoffelVariational
import PersymmetricExtremals.Jacobi.AppendixOrthogonalizationData
import PersymmetricExtremals.Jacobi.AppendixCutoffWeightRates

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

variable {β : ℝ} (hβ : -1<β) {n : ℕ}

private theorem cutoff_mul_weight_factor (i : Fin (n+1)) :
    appendixSmoothedCutoffProduct hβ n ((shiftedNodes hβ n).value i)*appendixCutoffWeightFactor hβ i=
      (shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i := by
  unfold appendixCutoffWeightFactor
  have h := appendix_smoothed_cutoff_all_sizes_pos hβ n ((shiftedNodes hβ n).value i)
  rw [mul_comm,div_mul_cancel₀ _ h.ne']

/-- Exact forward change-of-measure decomposition used on the model minimizer. -/
theorem appendix_christoffel_norm_forward (P : ℝ[X]) :
    let M₀ := shiftedModelMeasure hβ n
    let M := appendixTargetMeasure hβ n
    let w (i : Fin (n+1)) := appendixPolynomialWeight hβ i
    let z₀ := M₀.node
    let z := M.node
    let G := appendixSmoothedCutoffProduct hβ n
    let t (i : Fin (n+1)) := appendixCutoffWeightFactor hβ i
    let c := (appendixRawMass hβ n)⁻¹
    M.polynomialSquareMass P=
      c*(∑ i, w i*G (z₀ i)*(P.eval (z₀ i))^2)+
        c*(∑ i, w i*G (z₀ i)*((t i-1)*(P.eval (z i))^2+
          (P.eval (z i))^2-(P.eval (z₀ i))^2)) := by
  let M₀ := shiftedModelMeasure hβ n
  let M := appendixTargetMeasure hβ n
  let w (i : Fin (n+1)) := appendixPolynomialWeight hβ i
  let z₀ := M₀.node
  let z := M.node
  let G := appendixSmoothedCutoffProduct hβ n
  let t (i : Fin (n+1)) := appendixCutoffWeightFactor hβ i
  let c := (appendixRawMass hβ n)⁻¹
  let θ (i : Fin (n+1)) := (shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i
  change (∑ i, M.weight i*(P.eval (z i))^2)=
    c*(∑ i, w i*G (z₀ i)*(P.eval (z₀ i))^2)+
      c*(∑ i, w i*G (z₀ i)*((t i-1)*(P.eval (z i))^2+
        (P.eval (z i))^2-(P.eval (z₀ i))^2))
  rw [←mul_add,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hM : M.weight i=c*(w i*θ i) := appendix_target_measure_weight hβ i
  have hG : G (z₀ i)*t i=θ i := cutoff_mul_weight_factor hβ i
  rw [hM,←hG]
  ring

/-- Exact reverse change of measure with the reciprocal cutoff. -/
theorem appendix_christoffel_norm_reverse (P : ℝ[X]) :
    let M₀ := shiftedModelMeasure hβ n
    let M := appendixTargetMeasure hβ n
    let w (i : Fin (n+1)) := appendixPolynomialWeight hβ i
    let W (i : Fin (n+1)) := appendixRawWeight hβ i
    let z₀ := M₀.node
    let z := M.node
    let G := appendixSmoothedCutoffProduct hβ n
    let t (i : Fin (n+1)) := appendixCutoffWeightFactor hβ i
    let c := (appendixRawMass hβ n)⁻¹
    M₀.polynomialSquareMass P=
      c⁻¹*(∑ i, M.weight i*(P.eval (z i))^2/(G (z i)))+
        (∑ i, W i*(P.eval (z i))^2*((G (z₀ i)*t i)⁻¹-(G (z i))⁻¹))+
        (∑ i, w i*((P.eval (z₀ i))^2-(P.eval (z i))^2)) := by
  let M₀ := shiftedModelMeasure hβ n
  let M := appendixTargetMeasure hβ n
  let w (i : Fin (n+1)) := appendixPolynomialWeight hβ i
  let W (i : Fin (n+1)) := appendixRawWeight hβ i
  let z₀ := M₀.node
  let z := M.node
  let G := appendixSmoothedCutoffProduct hβ n
  let t (i : Fin (n+1)) := appendixCutoffWeightFactor hβ i
  let c := (appendixRawMass hβ n)⁻¹
  let θ (i : Fin (n+1)) := (shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i
  have hc : 0<c := inv_pos_of_pos (appendix_raw_mass_pos hβ n)
  change (∑ i, M₀.weight i*(P.eval (z₀ i))^2)=
    c⁻¹*(∑ i, M.weight i*(P.eval (z i))^2/(G (z i)))+
      (∑ i, W i*(P.eval (z i))^2*((G (z₀ i)*t i)⁻¹-(G (z i))⁻¹))+
      (∑ i, w i*((P.eval (z₀ i))^2-(P.eval (z i))^2))
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hw : M₀.weight i=w i := (cosine_spectral_weights_shifted hβ i).symm
  have hM : M.weight i=c*W i := appendix_target_measure_weight hβ i
  have hG : G (z₀ i)*t i=θ i := cutoff_mul_weight_factor hβ i
  have hθ : 0<θ i := by
    change 0<(shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i
    rw [(shiftedNodes hβ n).gapRatio_eq]
    exact div_pos ((shiftedNodes hβ n).gapProduct_pos i) ((articleNodes β hβ (n+1)).gapProduct_pos i)
  have hW : W i=w i*θ i := rfl
  rw [hw,hM,hG,hW]
  have hz : 0<G (z i) := appendix_smoothed_cutoff_all_sizes_pos hβ n (z i)
  field_simp [hc.ne',hθ.ne',hz.ne']
  ring

/-- The relative error between the two Christoffel minima. -/
def appendixChristoffelError (n m : ℕ) : ℝ :=
  let M₀ := shiftedModelMeasure hβ n
  let M := appendixTargetMeasure hβ n
  let z₀ := M₀.node 0
  let z := M.node 0
  let c := (appendixRawMass hβ n)⁻¹
  let G := appendixSmoothedCutoffProduct hβ n
  M.christoffelValue m z/(c*G z₀*M₀.christoffelValue m z₀)-1

theorem appendix_christoffel_error_identity (n m : ℕ) (hm : 0<m) :
    let M₀ := shiftedModelMeasure hβ n
    let M := appendixTargetMeasure hβ n
    let z₀ := M₀.node 0
    let z := M.node 0
    let c := (appendixRawMass hβ n)⁻¹
    let G := appendixSmoothedCutoffProduct hβ n
    M.christoffelValue m z=(c*G z₀)*(M₀.christoffelValue m z₀)*(1+appendixChristoffelError hβ n m) := by
  dsimp only [appendixChristoffelError]
  let M₀ := shiftedModelMeasure hβ n
  let M := appendixTargetMeasure hβ n
  let y := M₀.node 0
  let z := M.node 0
  let c := (appendixRawMass hβ n)⁻¹
  let G := appendixSmoothedCutoffProduct hβ n
  let a := c*G y*M₀.christoffelValue m y
  have ha : 0<a := mul_pos (mul_pos (inv_pos_of_pos (appendix_raw_mass_pos hβ n))
    (appendix_smoothed_cutoff_all_sizes_pos hβ n y)) (inv_pos_of_pos (M₀.christoffelKernel_pos hm y))
  change M.christoffelValue m z=a*(1+(M.christoffelValue m z/a-1))
  rw [show 1+(M.christoffelValue m z/a-1)=M.christoffelValue m z/a by ring,
    mul_comm a,div_mul_cancel₀ _ ha.ne']

/-- The finite initial part can be absorbed in the same published relative error for A.14. -/
theorem appendix_christoffel_absorb_small_sizes (n₀ : ℕ) (A : ℝ) (hA : 0<A)
    (h : ∀ n≥n₀, ∀ m : ℕ, 0<m → m≤(n+1)/2+1 →
      |appendixChristoffelError hβ n m|≤A/(((n:ℝ)+1)*(m:ℝ))) :
    ∃ C > (0:ℝ), ∀ n m : ℕ, 0<m → m≤(n+1)/2+1 →
      |appendixChristoffelError hβ n m|≤C/(((n:ℝ)+1)*(m:ℝ)) := by
  let E (n m : ℕ) := ((n:ℝ)+1)*(m:ℝ)*|appendixChristoffelError hβ n m|
  let Q (n : ℕ) := ∑ m ∈ Finset.range (n+2), E n m
  let C := A+∑ n ∈ Finset.range n₀, Q n
  have hE (n m : ℕ) : 0≤E n m := by dsimp only [E]; positivity
  have hQ (n : ℕ) : 0≤Q n := Finset.sum_nonneg fun m _ => hE n m
  have hS : 0≤∑ n ∈ Finset.range n₀, Q n := Finset.sum_nonneg fun n _ => hQ n
  refine ⟨C,add_pos_of_pos_of_nonneg hA hS,?_⟩
  intro n m hm hM
  have hNm : 0<((n:ℝ)+1)*(m:ℝ) := mul_pos (by positivity) (by exact_mod_cast hm)
  by_cases hn : n₀≤n
  · exact (h n hn m hm hM).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hS) hNm.le)
  · apply (le_div_iff₀ hNm).mpr
    rw [mul_comm]
    change E n m≤C
    have hm' : m∈Finset.range (n+2) := Finset.mem_range.mpr (by omega)
    calc
      _ ≤ Q n := Finset.single_le_sum (fun k _ => hE n k) hm'
      _ ≤ ∑ k ∈ Finset.range n₀, Q k :=
        Finset.single_le_sum (fun k _ => hQ k) (Finset.mem_range.mpr (lt_of_not_ge hn))
      _ ≤ _ := le_add_of_nonneg_left hA.le

end
end PersymmetricExtremals
