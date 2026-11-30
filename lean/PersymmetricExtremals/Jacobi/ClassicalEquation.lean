import PersymmetricExtremals.Jacobi.ClassicalGeometry

namespace PersymmetricExtremals.Jacobi

open Polynomial
open scoped Interval

noncomputable section

theorem classical_ode {a b : ℝ} (ha : -1 < a) (n : ℕ) (x : ℝ) :
    (1 - x^2) * (classical a b n).derivative.derivative.eval x +
      (b - a - (a + b + 2) * x) * (classical a b n).derivative.eval x +
      (n : ℝ) * (n + a + b + 1) * (classical a b n).eval x = 0 := by
  let q := shiftedPolynomial a b n
  let y := C (1 / 2 : ℝ) * (1 - (X : ℝ[X]))
  have hy : y.derivative = C (-1 / 2) := by
    dsimp [y]
    norm_num [derivative_C_mul]
  have hp : classical a b n = C (endpointBinomial a n) * q.comp y := rfl
  have hd : (classical a b n).derivative =
      C (endpointBinomial a n) * (q.derivative.comp y * C (-1 / 2)) := by
    rw [hp, derivative_C_mul, derivative_comp, hy, mul_comm (C (-1 / 2))]
  have hdd : (classical a b n).derivative.derivative =
      C (endpointBinomial a n) * ((q.derivative.derivative.comp y * C (-1 / 2)) * C (-1 / 2)) := by
    rw [hd, derivative_C_mul, derivative_mul, derivative_C, mul_zero, add_zero,
      derivative_comp, hy, mul_comm (C (-1 / 2)) ((q.derivative.derivative).comp y)]
  have hq := congrArg (fun p : ℝ[X] => p.eval ((1 - x) / 2))
    (shiftedPolynomial_equation (b := b) ha n)
  change (((X * q.derivative.derivative - X * (X * q.derivative.derivative) +
    C (a + 1) * q.derivative - C (a + b + 2) * (X * q.derivative) +
    C ((n : ℝ) * (n + a + b + 1)) * q) : ℝ[X]).eval ((1 - x) / 2) = (0 : ℝ[X]).eval _) at hq
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_zero] at hq
  rw [hdd, hd, classical_eval]
  simp only [eval_mul, eval_C, eval_comp]
  have hyx : y.eval x = (1 - x) / 2 := by dsimp [y]; simp [div_eq_mul_inv, mul_comm]
  rw [hyx]
  linear_combination endpointBinomial a n * hq

theorem classical_orthogonal {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < n) :
    ∫ x in (-1 : ℝ)..1, (1 - x)^a * (1 + x)^b * ((classical a b n).eval x * q.eval x) = 0 := by
  let g (x : ℝ) := (1 - x)^a * (1 + x)^b * ((classical a b n).eval x * q.eval x)
  let r := q.comp (1 - C (2 : ℝ) * X)
  have hr : r.natDegree < n := by
    have hc : ((1 - C (2 : ℝ) * X)).natDegree = 1 := by
      rw [show (1 - C (2 : ℝ) * X) = -(C (2 : ℝ) * X - C 1) by simp,
        natDegree_neg, natDegree_sub_C, natDegree_C_mul_X _ (by norm_num)]
    dsimp [r]
    rw [natDegree_comp, hc, mul_one]
    exact hq
  have hct : (∫ x in (0 : ℝ)..1, g (1 - 2 * x)) =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, g x := by
    convert intervalIntegral.integral_comp_sub_mul (f := g) (a := (0 : ℝ)) (b := 1)
      (c := 2) (by norm_num) 1 using 1
    norm_num
  have hweight (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      g (1 - 2 * t) = 2^a * 2^b *
        (weight a b t * ((classical a b n).eval (1 - 2 * t) * r.eval t)) := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 :=
      by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    unfold g weight r
    rw [show 1 - (1 - 2 * t) = 2 * t by ring,
      show 1 + (1 - 2 * t) = 2 * (1 - t) by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht'.1,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr ht'.2)]
    simp only [eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    ring
  rw [intervalIntegral.integral_congr hweight, intervalIntegral.integral_const_mul,
    classical_orthogonal_shifted ha hb hr, mul_zero] at hct
  change (∫ x in (-1 : ℝ)..1, g x) = 0
  linarith

end
end PersymmetricExtremals.Jacobi
