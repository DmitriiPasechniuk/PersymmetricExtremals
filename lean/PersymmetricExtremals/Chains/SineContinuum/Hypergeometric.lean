import PersymmetricExtremals.Chains.SineJacobi.Profile
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace PersymmetricExtremals.Chains.SineContinuum

open Polynomial Real Set MeasureTheory
open scoped Interval
noncomputable section

/-- The ordinary hypergeometric function used in the article. -/
def hypergeometricF (p : ℝ) : ℝ := ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 p

private def halfPochhammer (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval (1 / 2) / n.factorial

private theorem halfPochhammer_succ (n : ℕ) :
    halfPochhammer (n + 1) = ((n : ℝ) + 1 / 2) / (n + 1) * halfPochhammer n := by
  unfold halfPochhammer
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_mul_eq_div_div]
  ring

private theorem halfPochhammer_nonneg (n : ℕ) : 0 ≤ halfPochhammer n :=
  (div_pos (ascPochhammer_pos _ _ (by norm_num)) (by exact_mod_cast Nat.factorial_pos n)).le

private theorem halfPochhammer_le_one (n : ℕ) : halfPochhammer n ≤ 1 := by
  induction n with
  | zero => simp [halfPochhammer]
  | succ n ih =>
    rw [halfPochhammer_succ]
    have h : ((n : ℝ) + 1 / 2) / (n + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    exact (mul_le_of_le_one_left (halfPochhammer_nonneg n) h).trans ih

private theorem ellBinomial (n : ℕ) : Ring.choose ((1 / 2 : ℝ) + n - 1) n = halfPochhammer n := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_cast, Polynomial.ascPochhammer_smeval_eq_eval]
  have h : (1 / 2 : ℝ) + n - 1 - n + 1 = 1 / 2 := by ring
  rw [h]
  simp [halfPochhammer, div_eq_mul_inv, mul_comm]

private theorem sinEvenIntegral (n : ℕ) :
    (∫ x in (0 : ℝ)..(π / 2), sin x ^ (2 * n)) = (π / 2) * halfPochhammer n := by
  induction n with
  | zero => simp [halfPochhammer]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, integral_sin_pow, ih, halfPochhammer_succ]
    simp only [sin_zero, pow_succ, mul_zero, cos_pi_div_two, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring

theorem hypergeometricF_tsum (p : ℝ) :
    hypergeometricF p = ∑' n : ℕ, halfPochhammer n ^ 2 * p ^ n := by
  rw [hypergeometricF, ordinaryHypergeometric_eq_tsum]
  apply tsum_congr
  intro n
  rw [ascPochhammer_eval_one]
  simp only [halfPochhammer, smul_eq_mul]
  ring

/-- Euler's integral for the parameters `(1/2,1/2;1)`. -/
theorem ellipticK_parameter_eq_F {p : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1) :
    Chains.SineJacobi.ellipticK p = (π / 2) * hypergeometricF p := by
  let f (n : ℕ) (x : ℝ) := halfPochhammer n * p^n * sin x^(2*n)
  have hfun (n : ℕ) : Continuous (f n) := by unfold f; fun_prop
  have hnon (n : ℕ) (x : ℝ) : 0 ≤ f n x :=
    mul_nonneg (mul_nonneg (halfPochhammer_nonneg n) (pow_nonneg hp _))
      (Even.pow_nonneg ⟨n, by omega⟩ _)
  have hcoeff (n : ℕ) :
      (∫ x in Ioc (0 : ℝ) (π / 2), f n x) =
        (π / 2) * (halfPochhammer n ^ 2 * p ^ n) := by
    rw [← intervalIntegral.integral_of_le (by positivity)]
    unfold f
    rw [intervalIntegral.integral_const_mul, sinEvenIntegral]
    ring
  have hsum : Summable (fun n : ℕ => (π / 2) * (halfPochhammer n ^ 2 * p ^ n)) := by
    apply Summable.mul_left
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (pow_nonneg hp _)) ?_
      (summable_geometric_of_lt_one hp hp₁)
    intro n
    apply mul_le_of_le_one_left (pow_nonneg hp _)
    nlinarith [halfPochhammer_le_one n, halfPochhammer_nonneg n]
  have hpoint (x : ℝ) : (∑' n, f n x) = 1 / sqrt (1 - p * sin x ^ 2) := by
    let z := p * sin x ^ 2
    have hz₀ : 0 ≤ z := by dsimp [z]; positivity
    have hz₁ : z < 1 := by
      have hsq := sin_sq_add_cos_sq x
      have hle : sin x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cos x)]
      exact (mul_le_of_le_one_right hp hle).trans_lt hp₁
    have hz : z ∈ Metric.eball (0 : ℝ) (1 : ENNReal) := by
      rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hz₀]
      simpa only [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)] using hz₁
    have h := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum hz
    simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ellBinomial,
      ← sqrt_eq_rpow] at h
    apply HasSum.tsum_eq
    convert h using 1
    funext n
    simp [f, z, mul_pow, pow_mul, mul_assoc]
  rw [Chains.SineJacobi.ellipticK, hypergeometricF_tsum,
    intervalIntegral.integral_of_le (by positivity), ← tsum_mul_left]
  have he := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioc (0 : ℝ) (π / 2)))
    (fun n => ((hfun n).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (by simpa only [Real.norm_of_nonneg (hnon _ _), hcoeff] using hsum)
  simp only [hcoeff, hpoint] at he
  exact he.symm

end
end PersymmetricExtremals.Chains.SineContinuum
