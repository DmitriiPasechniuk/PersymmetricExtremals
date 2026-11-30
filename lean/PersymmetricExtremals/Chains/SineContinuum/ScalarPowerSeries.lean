import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set
noncomputable section

/-- The real sum of a scalar power series. -/
def scalarPowerSeries (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, a n * x^n

def derivativeCoefficients (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * a (n+1)

private theorem summable_polynomial_geometric (d : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ)+1)^d*r^n) := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one d
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr.le])).comp_injective Nat.succ_injective
  refine (h.mul_left r⁻¹).congr ?_
  intro n
  change r⁻¹ * (((n+1 : ℕ) : ℝ)^d * r^(n+1)) = _
  rw [Nat.cast_succ, pow_succ]
  field_simp [hr.ne']

theorem scalarPowerSeries_summable (a : ℕ → ℝ) (C : ℝ) (d : ℕ)
    (h : ∀ n, ‖a n‖ ≤ C * ((n : ℝ)+1)^d) {r x : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hx : ‖x‖ ≤ r) : Summable (fun n => a n * x^n) := by
  apply Summable.of_norm_bounded ((summable_polynomial_geometric d hr hr₁).mul_left C)
  intro n
  rw [norm_mul, norm_pow, ← mul_assoc]
  exact mul_le_mul (h n) (pow_le_pow_left₀ (norm_nonneg _) hx _) (pow_nonneg (norm_nonneg _) _)
    ((norm_nonneg _).trans (h n))

theorem derivativeCoefficients_bound (a : ℕ → ℝ) (C : ℝ) (d : ℕ)
    (hC : 0 ≤ C) (h : ∀ n, ‖a n‖ ≤ C * ((n : ℝ)+1)^d) (n : ℕ) :
    ‖derivativeCoefficients a n‖ ≤ C * (2:ℝ)^d * ((n : ℝ)+1)^(d+1) := by
  have hn : 0 ≤ (n : ℝ)+1 := by positivity
  have he : ((n+1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ)+1) := by push_cast; linarith
  have h' := pow_le_pow_left₀ (by positivity) he d
  unfold derivativeCoefficients
  rw [norm_mul, Real.norm_of_nonneg hn]
  calc
    _ ≤ ((n : ℝ)+1) * (C * (((n+1 : ℕ) : ℝ)+1)^d) :=
      mul_le_mul_of_nonneg_left (h _) hn
    _ ≤ ((n : ℝ)+1) * (C * (2 * ((n : ℝ)+1))^d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' hC) hn
    _ = _ := by rw [mul_pow, pow_succ]; ring

/-- Termwise differentiation on the open interval of convergence. -/
theorem scalarPowerSeries_hasDerivAt (a : ℕ → ℝ) (C : ℝ) (d : ℕ)
    (hC : 0 ≤ C) (h : ∀ n, ‖a n‖ ≤ C * ((n : ℝ)+1)^d) {x : ℝ} (hx : ‖x‖ < 1) :
    HasDerivAt (scalarPowerSeries a) (scalarPowerSeries (derivativeCoefficients a) x) x := by
  let r := (‖x‖ + 1)/2
  have hr : 0 < r := by
    change 0 < (‖x‖ + 1)/2
    positivity
  have hr₁ : r < 1 := by
    change (‖x‖ + 1)/2 < 1
    linarith
  have hxr : x ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖x‖ < (‖x‖+1)/2
    linarith
  let f (n : ℕ) (y : ℝ) := a n * y^n
  let f' (n : ℕ) (y : ℝ) := (a n * (n : ℝ)) * y^(n-1)
  let u (n : ℕ) := (C / r) * ((n : ℝ)+1)^(d+1) * r^n
  have hu : Summable u := by
    simpa only [u, mul_assoc] using (summable_polynomial_geometric (d+1) hr hr₁).mul_left (C / r)
  have hderiv (n : ℕ) (y : ℝ) : HasDerivAt (f n) (f' n y) y := by
    simpa only [f, f', id_eq, mul_one, mul_assoc] using
      ((hasDerivAt_pow n y).const_mul (a n))
  have hbnd (n : ℕ) (y : ℝ) (hy : y ∈ Metric.ball (0 : ℝ) r) : ‖f' n y‖ ≤ u n := by
    have hnorm : ‖y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    cases n with
    | zero => simp only [f', Nat.cast_zero, mul_zero, zero_mul, norm_zero]; dsimp [u]; positivity
    | succ n =>
      have hn : 0 ≤ (n : ℝ)+1 := by positivity
      have he : (n : ℝ)+1 ≤ (n : ℝ)+1+1 := by linarith
      have hd' : ‖a (n+1) * ((n : ℝ)+1)‖ ≤ C * ((n : ℝ)+1+1)^(d+1) := by
        rw [norm_mul, Real.norm_of_nonneg hn, pow_succ, ← mul_assoc]
        have ha := h (n+1)
        push_cast at ha
        exact mul_le_mul ha he hn (by positivity)
      have hpower := pow_le_pow_left₀ (norm_nonneg y) hnorm.le n
      simp only [f', Nat.cast_succ, Nat.succ_sub_one, norm_mul, norm_pow]
      calc
        _ ≤ C * ((n : ℝ)+1+1)^(d+1) * r^n := by
          rw [norm_mul] at hd'
          exact mul_le_mul hd' hpower (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = u (n+1) := by
          simp only [u, Nat.cast_succ, pow_succ r]
          field_simp [hr.ne']
  have h₀ : (0 : ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hs₀ : Summable (fun n => f n 0) :=
    scalarPowerSeries_summable a C d h hr hr₁ (by simpa using hr.le)
  have hseries := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected (fun n y _ => hderiv n y) hbnd h₀ hs₀ hxr
  have hderivs := Summable.of_norm_bounded hu (fun n => hbnd n x hxr)
  have hsum : (∑' n, f' n x) = scalarPowerSeries (derivativeCoefficients a) x := by
    rw [hderivs.tsum_eq_zero_add]
    simp only [scalarPowerSeries, f', derivativeCoefficients, Nat.cast_zero, Nat.cast_succ,
      mul_zero, zero_mul, zero_add, Nat.add_sub_cancel_right]
    apply tsum_congr
    intro n
    ring
  rw [hsum] at hseries
  exact hseries

end
end PersymmetricExtremals.Chains.SineContinuum
