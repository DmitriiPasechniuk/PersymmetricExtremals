import PersymmetricExtremals.Chains.SineContinuum.HypergeometricEndpoint

namespace PersymmetricExtremals.Chains.SineContinuum

open Polynomial Real
open scoped BigOperators
noncomputable section

/-- Coefficients of the regular branch at zero. -/
def regularCoefficient (n : ℕ) : ℝ :=
  ((ascPochhammer ℝ n).eval (1/2) / n.factorial)^2

/-- The corrections in the logarithmic branch of Section 6.6. -/
def logarithmicCorrection (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, 2 / (((k : ℝ) + 1) * (2*k + 1))

/-- The analytic part of `π F(1-p)` after removing `-F(p) log p`. -/
def logarithmicCoefficient (n : ℕ) : ℝ :=
  regularCoefficient n * (log 16 - logarithmicCorrection n)

theorem regularCoefficient_zero : regularCoefficient 0 = 1 := by simp [regularCoefficient]

theorem regularCoefficient_succ (n : ℕ) :
    regularCoefficient (n+1) * ((n : ℝ)+1)^2 =
      regularCoefficient n * ((n : ℝ) + 1/2)^2 := by
  unfold regularCoefficient
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h' : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem regularCoefficient_nonneg (n : ℕ) : 0 ≤ regularCoefficient n := sq_nonneg _

theorem regularCoefficient_le_one (n : ℕ) : regularCoefficient n ≤ 1 := by
  induction n with
  | zero => simp [regularCoefficient_zero]
  | succ n ih =>
    have hn : 0 < (n : ℝ) + 1 := by positivity
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hn)).mp
    rw [regularCoefficient_succ]
    have h : (n : ℝ) + 1/2 ≤ n+1 := by linarith
    have h' := pow_le_pow_left₀ (by positivity) h 2
    calc
      _ ≤ 1 * ((n : ℝ)+1/2)^2 := mul_le_mul_of_nonneg_right ih (sq_nonneg _)
      _ ≤ _ := by simpa using h'

theorem logarithmicCorrection_zero : logarithmicCorrection 0 = 0 := by
  simp [logarithmicCorrection]

theorem logarithmicCorrection_succ (n : ℕ) :
    logarithmicCorrection (n+1) =
      logarithmicCorrection n + 2 / (((n : ℝ)+1)*(2*n+1)) :=
  Finset.sum_range_succ _ _

theorem logarithmicCoefficient_recurrence (n : ℕ) :
    logarithmicCoefficient (n+1) * ((n : ℝ)+1)^2 -
      logarithmicCoefficient n * ((n : ℝ)+1/2)^2 =
      2 * (n+1) * regularCoefficient (n+1) - (2*n+1) * regularCoefficient n := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hm : (0 : ℝ) < 2*(n : ℝ) + 1 := by positivity
  have he := regularCoefficient_succ n
  have he' : regularCoefficient (n+1) =
      regularCoefficient n * ((n : ℝ)+1/2)^2 / ((n : ℝ)+1)^2 :=
    (eq_div_iff (pow_ne_zero 2 hn.ne')).mpr he
  unfold logarithmicCoefficient
  rw [logarithmicCorrection_succ, he']
  field_simp
  ring

theorem hypergeometricF_regular_series (p : ℝ) :
    hypergeometricF p = ∑' n : ℕ, regularCoefficient n * p^n := by
  rw [hypergeometricF, ordinaryHypergeometric_eq_tsum]
  apply tsum_congr
  intro n
  rw [ascPochhammer_eval_one]
  simp only [regularCoefficient, smul_eq_mul]
  ring

theorem regularCoefficient_halved_recurrence (n : ℕ) :
    regularCoefficient (n+1) / (2 : ℝ)^(n+1) =
      (regularCoefficient n / (2 : ℝ)^n) * (2*(n : ℝ)+1)^2 / (8*((n : ℝ)+1)^2) := by
  have h : (n : ℝ)+1 ≠ 0 := by positivity
  have hn : regularCoefficient (n+1) =
      regularCoefficient n * ((n : ℝ)+1/2)^2 / ((n : ℝ)+1)^2 :=
    (eq_div_iff (pow_ne_zero 2 h)).mpr (regularCoefficient_succ n)
  rw [hn, pow_succ]
  field_simp
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
