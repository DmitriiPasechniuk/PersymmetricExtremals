import PersymmetricExtremals.Jacobi.AppendixPolynomialGeometry
import Mathlib.Analysis.PSeries

namespace PersymmetricExtremals

open Real
noncomputable section

def appendixWeightRate (k : ℕ) : ℝ := log (2+(k:ℝ))/(k:ℝ)^2

theorem appendixWeightRate_nonneg (k : ℕ) : 0≤appendixWeightRate k := by
  exact div_nonneg (log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) k])) (sq_nonneg _)

theorem appendix_weight_rate_sum :
    ∃ C > (0:ℝ), ∀ n : ℕ,
      (∑ i : Fin (n+1), appendixWeightRate (appendixFarIndex i))≤C ∧
      (∑ i : Fin (n+1), appendixWeightRate (appendixPairEdgeIndex i))≤2*C := by
  let u (j : ℕ) := (((j:ℝ)+1)^(3/2:ℝ))⁻¹
  have hu : Summable u := by
    have H : Summable (fun j : ℕ => ((j:ℝ)^(3/2:ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hEq : (fun j : ℕ => ((j:ℝ)^(3/2:ℝ))⁻¹) ∘ Nat.succ=u := by
      funext j
      simp only [u,Function.comp_apply,Nat.cast_succ]
    exact hEq ▸ H.comp_injective Nat.succ_injective
  have hUN (j : ℕ) : 0≤u j := by dsimp only [u]; positivity
  let C := 1+4*∑' j, u j
  have hC : 0<C := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by norm_num) (tsum_nonneg hUN))
  have hBound (j : ℕ) : appendixWeightRate (j+1)≤4*u j := by
    let k := (j:ℝ)+1
    have hk : 0<k := by dsimp only [k]; positivity
    have hk₁ : 1≤k := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have h2 : 0<2+k := by positivity
    have hlog : log (2+k)≤4*sqrt k := by
      calc
        _ = 2*log (sqrt (2+k)) := by rw [sqrt_eq_rpow,log_rpow h2]; ring
        _ ≤ 2*sqrt (2+k) := by
          linarith only [log_le_sub_one_of_pos (sqrt_pos_of_pos h2)]
        _ ≤ 2*sqrt (4*k) := mul_le_mul_of_nonneg_left
          (sqrt_le_sqrt (by linarith only [hk₁])) (by norm_num)
        _ = _ := by rw [sqrt_mul (by norm_num : (0:ℝ)≤4),show sqrt (4:ℝ)=2 by norm_num]; ring
    rw [appendixWeightRate,Nat.cast_succ]
    change log (2+k)/k^2≤4*u j
    calc
      _ ≤ (4*sqrt k)/k^2 := div_le_div_of_nonneg_right hlog (sq_nonneg _)
      _ = _ := by
        change (4*sqrt k)/k^2=4*(k^(3/2:ℝ))⁻¹
        rw [mul_div_assoc,sqrt_eq_rpow,← rpow_natCast,← rpow_sub hk,
          show (1:ℝ)/2-((2:ℕ):ℝ)= -(3/2) by norm_num,rpow_neg hk.le]
  refine ⟨C,hC,?_⟩
  intro n
  have hNear : (∑ i : Fin (n+1), appendixWeightRate (i.val+1))≤C := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => appendixWeightRate (j+1))]
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), 4*u j := Finset.sum_le_sum fun j _ => hBound j
      _ = 4*(∑ j ∈ Finset.range (n+1), u j) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4*(∑' j, u j) := mul_le_mul_of_nonneg_left
        (hu.sum_le_tsum _ fun j _ => hUN j) (by norm_num)
      _ ≤ _ := le_add_of_nonneg_left zero_le_one
  have hFar : (∑ i : Fin (n+1), appendixWeightRate (appendixFarIndex i))≤C := by
    have hEq (i : Fin (n+1)) : appendixFarIndex i=(Fin.rev i).val+1 := by
      simp only [appendixFarIndex,Fin.val_rev]
      have H := i.isLt
      omega
    simp_rw [hEq]
    exact (Equiv.sum_comp Fin.revPerm (fun i : Fin (n+1) => appendixWeightRate (i.val+1))).le.trans hNear
  refine ⟨hFar,?_⟩
  have hMin (i : Fin (n+1)) : appendixWeightRate (appendixPairEdgeIndex i)≤
      appendixWeightRate (i.val+1)+appendixWeightRate (appendixFarIndex i) := by
    by_cases hi : appendixNearHalf i
    · rw [appendixPairEdgeIndex_of_near hi]
      exact le_add_of_nonneg_right (appendixWeightRate_nonneg _)
    · rw [appendixPairEdgeIndex_of_far hi]
      exact le_add_of_nonneg_left (appendixWeightRate_nonneg _)
  calc
    _ ≤ ∑ i : Fin (n+1), (appendixWeightRate (i.val+1)+appendixWeightRate (appendixFarIndex i)) :=
      Finset.sum_le_sum fun i _ => hMin i
    _ ≤ C+C := by rw [Finset.sum_add_distrib]; exact add_le_add hNear hFar
    _ = _ := by ring

end
end PersymmetricExtremals
