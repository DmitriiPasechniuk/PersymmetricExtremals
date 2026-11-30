import PersymmetricExtremals.Finite.CosineLegendreCells
import Mathlib.NumberTheory.Harmonic.Bounds

namespace PersymmetricExtremals.Finite.CosineModel

open Real
noncomputable section

private theorem oneThird_le_shift {β : ℝ} (hβ : -1 < β) :
    (1/3 : ℝ) ≤ legendreShift β := by
  unfold legendreShift center betaRight
  linarith

private theorem shift_term_comparison {β : ℝ} (hβ : -1 < β) (m : ℕ) :
    ((m:ℝ)+1)/3 ≤ (m:ℝ)+legendreShift β := by
  linarith only [Nat.cast_nonneg (α := ℝ) m, oneThird_le_shift hβ]

theorem legendre_harmonic_sum {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    (∑ m ∈ Finset.range n, 1/((m:ℝ)+legendreShift β)) ≤ 3*(1+log (n:ℝ)) := by
  have he : (∑ m ∈ Finset.range n, (1:ℝ)/((m:ℝ)+1)) = (harmonic n : ℝ) := by
    rw [harmonic]
    push_cast
    simp only [one_div]
  calc
    _ ≤ ∑ m ∈ Finset.range n, 3*(1/((m:ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro m _
      have h₀ : 0 < ((m:ℝ)+1)/3 := by positivity
      calc
        _ ≤ 1/(((m:ℝ)+1)/3) :=
          one_div_le_one_div_of_le h₀ (shift_term_comparison hβ m)
        _ = _ := by
          have hm : (m:ℝ)+1 ≠ 0 := by positivity
          field_simp [hm]
    _ = 3*(harmonic n : ℝ) := by rw [← Finset.mul_sum, he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by norm_num)

private theorem inverse_cube_le_difference {x : ℝ} (hx : 1 ≤ x) :
    1/x^3 ≤ 2*(1/x^2 - 1/(x+1)^2) := by
  have hx₀ : 0 < x := (by norm_num : (0:ℝ) < 1).trans_le hx
  have hx₁ : 0 < x+1 := by positivity
  have hden : x^2*(x+1) ≤ 2*x^3 := by
    have he := mul_le_mul_of_nonneg_left (show x+1 ≤ 2*x by linarith only [hx]) (sq_nonneg x)
    linarith only [show x^2*(2*x)=2*x^3 by ring,he]
  have hrec := one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hx₀) hx₁) hden
  have hΔ : 0 ≤ 1/x-1/(x+1) := by
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hx₀ (by linarith))
  have hp : 0 ≤ 1/(x+1) := by positivity
  calc
    _ = 2*(1/(2*x^3)) := by ring
    _ ≤ 2*(1/(x^2*(x+1))) := mul_le_mul_of_nonneg_left hrec (by norm_num)
    _ = 2*(1/x-1/(x+1))*(1/x) := by
      field_simp [hx₀.ne',hx₁.ne']
      ring
    _ ≤ _ := by
      have hsq (z : ℝ) : 1/z^2 = (1/z)^2 := by rw [div_pow,one_pow]
      rw [hsq,hsq]
      nlinarith only [mul_nonneg hΔ hp]

private theorem inverse_cube_sum_aux (i n : ℕ) (hin : i ≤ n) :
    (∑ m ∈ Finset.Ico i n, 1/((m:ℝ)+1)^3) ≤
      2*(1/((i:ℝ)+1)^2-1/((n:ℝ)+1)^2) := by
  induction n, hin using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn]
    have h := inverse_cube_le_difference (x := (n:ℝ)+1) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    push_cast
    linarith only [h,ih]

theorem legendre_inverse_cube_sum {β : ℝ} (hβ : -1 < β) (i n : ℕ) (hin : i ≤ n) :
    (∑ m ∈ Finset.Ico i n, 1/((m:ℝ)+legendreShift β)^3) ≤ 54/((i:ℝ)+1)^2 := by
  have hbase := inverse_cube_sum_aux i n hin
  calc
    _ ≤ ∑ m ∈ Finset.Ico i n, 27*(1/((m:ℝ)+1)^3) := by
      apply Finset.sum_le_sum
      intro m _
      have h₀ : 0 < ((m:ℝ)+1)/3 := by positivity
      have hp := pow_le_pow_left₀ h₀.le (shift_term_comparison hβ m) 3
      calc
        _ ≤ 1/(((m:ℝ)+1)/3)^3 := one_div_le_one_div_of_le (pow_pos h₀ _) hp
        _ = _ := by
          have hm : (m:ℝ)+1 ≠ 0 := by positivity
          field_simp [hm]
          norm_num
    _ ≤ 27* (2*(1/((i:ℝ)+1)^2-1/((n:ℝ)+1)^2)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ ≤ _ := by
      have hn : 0 ≤ 1/((n:ℝ)+1)^2 := by positivity
      have hp := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self (1/((i:ℝ)+1)^2) hn)
          (by norm_num : (0:ℝ) ≤ 2)) (by norm_num : (0:ℝ) ≤ 27)
      calc
        _ ≤ 27*(2*(1/((i:ℝ)+1)^2)) := hp
        _ = _ := by ring

end
end PersymmetricExtremals.Finite.CosineModel
