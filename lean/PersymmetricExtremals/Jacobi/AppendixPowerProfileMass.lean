import PersymmetricExtremals.Jacobi.AppendixNodeWeightSums
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace PersymmetricExtremals

open Real Set MeasureTheory
noncomputable section

/-- The right-endpoint Riemann sum of an integrable power has uniformly positive bounded mass. -/
theorem appendix_power_profile_mass {q : ℝ} (hq : -1<q) (n : ℕ) :
    let N := (n:ℝ)+1
    let F (i : Fin (n+1)) := (1/N)*((appendixFarIndex i:ℝ)/N)^q
    min 1 (1/(q+1))≤∑ i, F i ∧ (∑ i, F i)≤max 1 (1/(q+1)) := by
  let N := (n:ℝ)+1
  let F (i : Fin (n+1)) := (1/N)*((appendixFarIndex i:ℝ)/N)^q
  let a (j : ℕ) := (j:ℝ)/N
  let g (j : ℕ) := (1/N)*(a (j+1))^q
  let U := Finset.range (n+1)
  have hN : 0<N := by dsimp only [N]; positivity
  have hF : (∑ i, F i)=∑ j ∈ U, g j := by
    have h (i : Fin (n+1)) : appendixFarIndex i=(Fin.rev i).val+1 := by
      simp only [appendixFarIndex,Fin.val_rev]
      have H := i.isLt
      omega
    calc
      _ = ∑ i : Fin (n+1), g (Fin.rev i).val := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [F,h,g,a]
      _ = ∑ i : Fin (n+1), g i.val := Equiv.sum_comp Fin.revPerm (fun i : Fin (n+1) => g i.val)
      _ = _ := Fin.sum_univ_eq_sum_range g (n+1)
  have ha (j : ℕ) : 0≤a j := div_nonneg (Nat.cast_nonneg _) hN.le
  have hStep (j : ℕ) : a (j+1)-a j=1/N := by dsimp only [a]; push_cast; ring
  have hLE (j : ℕ) : a j≤a (j+1) := by
    linarith only [hStep j,div_pos zero_lt_one hN]
  have hOne (j : ℕ) (hj : j∈U) : a (j+1)≤1 := by
    apply (div_le_one hN).mpr
    simpa only [N,Nat.cast_succ] using
      (show ((j+1:ℕ):ℝ)≤((n+1:ℕ):ℝ) by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  have hPos (j : ℕ) : 0<a (j+1) := div_pos (by positivity) hN
  have hConst : (∑ _j ∈ U, 1/N)=1 := by
    simp only [U,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
    exact mul_one_div_cancel hN.ne'
  have hSum : (∑ j ∈ U, ∫ t in a j..a (j+1), t^q)=1/(q+1) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => intervalIntegral.intervalIntegrable_rpow' hq)]
    have h₀ : a 0=0 := by simp [a]
    have h₁ : a (n+1)=1 := by
      dsimp only [a,N]
      rw [Nat.cast_succ,div_self hN.ne']
    rw [h₀,h₁,integral_rpow (Or.inl hq),one_rpow,zero_rpow (by linarith only [hq]),sub_zero]
  have hG (j : ℕ) : (∫ _t in a j..a (j+1), (a (j+1))^q)=g j := by
    rw [intervalIntegral.integral_const,smul_eq_mul,hStep]
  change min 1 (1/(q+1))≤∑ i, F i ∧ (∑ i, F i)≤max 1 (1/(q+1))
  rw [hF]
  by_cases hq₀ : 0≤q
  · constructor
    · refine (min_le_right _ _).trans (hSum ▸ ?_)
      apply Finset.sum_le_sum
      intro j _
      rw [←hG]
      apply intervalIntegral.integral_mono_on (hLE j) (intervalIntegral.intervalIntegrable_rpow' hq)
        (intervalIntegrable_const)
      exact fun t ht => rpow_le_rpow ((ha j).trans ht.1) ht.2 hq₀
    · refine le_trans ?_ ((le_max_left _ _).trans_eq rfl)
      rw [←hConst]
      apply Finset.sum_le_sum
      intro j hj
      change (1/N)*(a (j+1))^q≤1/N
      have hPow : (a (j+1))^q≤1 := by
        simpa only [one_rpow] using rpow_le_rpow (hPos j).le (hOne j hj) hq₀
      exact mul_le_of_le_one_right (by positivity) hPow
  · constructor
    · refine (min_le_left _ _).trans ?_
      rw [←hConst]
      apply Finset.sum_le_sum
      intro j hj
      change 1/N≤(1/N)*(a (j+1))^q
      have hPow : 1≤(a (j+1))^q := by
        simpa only [rpow_zero] using rpow_le_rpow_of_exponent_ge (hPos j) (hOne j hj) (le_of_not_ge hq₀)
      exact le_mul_of_one_le_right (by positivity) hPow
    · refine le_trans ?_ (le_max_right _ _)
      rw [←hSum]
      apply Finset.sum_le_sum
      intro j _
      rw [←hG]
      apply intervalIntegral.integral_mono_on_of_le_Ioo (hLE j)
        (intervalIntegrable_const) (intervalIntegral.intervalIntegrable_rpow' hq)
      intro t ht
      exact rpow_le_rpow_of_nonpos ((ha j).trans_lt ht.1) ht.2.le (le_of_not_ge hq₀)

end
end PersymmetricExtremals
