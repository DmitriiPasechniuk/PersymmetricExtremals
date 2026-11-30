import PersymmetricExtremals.Chains.SineContinuum.LegendreRecurrence

/-! The polynomial equation for the square of a shifted Legendre polynomial, with
uniqueness from its constant coefficient. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Polynomial

private abbrev weight : Polynomial ℝ := X-X^2

private abbrev slope : Polynomial ℝ := 1-2*X

private def squareEquation (c : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  weight^2*p.derivative.derivative.derivative +
    C 3*weight*slope*p.derivative.derivative +
    (slope^2 + C (4*c-2)*weight)*p.derivative +
    C (2*c)*slope*p

private theorem squareEquation_square (c : ℝ) (p : Polynomial ℝ) :
    squareEquation c (p^2) =
      C 2*weight*p*(sturm c p).derivative +
        (C 6*weight*p.derivative + C 2*slope*p)*sturm c p := by
  simp [squareEquation, sturm, slope, derivative_pow, derivative_mul, map_add, map_sub, map_mul, C_ofNat]
  ring

private theorem squareEquation_sub (c : ℝ) (p q : Polynomial ℝ) :
    squareEquation c (p-q) = squareEquation c p-squareEquation c q := by
  simp only [squareEquation, map_sub]
  ring

private theorem shiftedDerivative_coeff_zero (p : Polynomial ℝ) {k d r : ℕ} (hr : r ≤ d)
    (hp : ∀ j ≤ k, p.coeff j = 0) : (X^d * (derivative^[r]) p).coeff k = 0 := by
  rw [coeff_X_pow_mul']
  split
  · rw [coeff_iterate_derivative, hp _ (by omega), smul_zero]
  · rfl

private theorem squareEquation_lower (c : ℝ) (p : Polynomial ℝ) (k : ℕ)
    (hp : ∀ j ≤ k, p.coeff j = 0) :
    (squareEquation c p).coeff k = ((k:ℝ)+1)^3*p.coeff (k+1) := by
  have hpoly : squareEquation c p =
      (X^2*p.derivative.derivative.derivative +
        C 3*(X*p.derivative.derivative) + p.derivative) +
      (-(C 2*(X^3*p.derivative.derivative.derivative)) +
        X^4*p.derivative.derivative.derivative -
        C 9*(X^2*p.derivative.derivative) +
        C 6*(X^3*p.derivative.derivative) +
        C (4*c-6)*(X*p.derivative) + C (6-4*c)*(X^2*p.derivative) +
        C (2*c)*p - C (4*c)*(X*p)) := by
    unfold squareEquation
    simp only [slope, map_sub, map_mul, C_ofNat]
    ring
  have hzero (d r : ℕ) (hr : r ≤ d) :
      (X^d * (derivative^[r]) p).coeff k = 0 :=
    shiftedDerivative_coeff_zero p hr hp
  have h₃ := hzero 3 3 (by omega)
  have h₄ := hzero 4 3 (by omega)
  have h₂ := hzero 2 2 (by omega)
  have h₃₂ := hzero 3 2 (by omega)
  have h₁ := hzero 1 1 (by omega)
  have h₂₁ := hzero 2 1 (by omega)
  have h₁₀ := hzero 1 0 (by omega)
  change (X^3*p.derivative.derivative.derivative).coeff k = 0 at h₃
  change (X^4*p.derivative.derivative.derivative).coeff k = 0 at h₄
  change (X^2*p.derivative.derivative).coeff k = 0 at h₂
  change (X^3*p.derivative.derivative).coeff k = 0 at h₃₂
  change (X^1*p.derivative).coeff k = 0 at h₁
  change (X^2*p.derivative).coeff k = 0 at h₂₁
  change (X^1*p).coeff k = 0 at h₁₀
  simp only [pow_one] at h₁ h₁₀
  rw [hpoly]
  simp only [coeff_add, coeff_neg, coeff_sub, coeff_C_mul, h₃, h₄, h₂, h₃₂, h₁, h₂₁,
    h₁₀, hp k le_rfl, mul_zero, neg_zero, add_zero, sub_zero]
  cases k with
  | zero => simp [coeff_derivative]
  | succ k =>
    rw [coeff_X_mul]
    simp only [coeff_derivative]
    cases k with
    | zero =>
      norm_num [coeff_X_pow_mul']
      ring
    | succ k =>
      have h := coeff_X_pow_mul p.derivative.derivative.derivative 2 k
      rw [show k+1+1 = k+2 by omega, h]
      simp only [coeff_derivative]
      have hj : k + 2 + 1 = k + 1 + 1 + 1 := by omega
      simp only [hj, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring

private theorem squareEquation_unique {c : ℝ} {p q : Polynomial ℝ}
    (hp : squareEquation c p = 0) (hq : squareEquation c q = 0)
    (h0 : p.coeff 0 = q.coeff 0) : p = q := by
  have hdiff : squareEquation c (p-q)=0 := by rw [squareEquation_sub, hp, hq, sub_zero]
  apply sub_eq_zero.mp
  ext j
  rw [coeff_zero]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simpa only [coeff_sub, sub_eq_zero] using h0
    | succ k =>
      have hk := squareEquation_lower c (p-q) k (fun i hi => ih i (by omega))
      rw [hdiff, coeff_zero] at hk
      exact (mul_eq_zero.mp hk.symm).resolve_left (by positivity)

/-- The polynomial equation in the Abel variable after composing with
`s = 4*x*(1-x)`. -/
private def momentEquation (c : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  C 2*(X^2-X^3)*p.derivative.derivative.derivative +
    (C 6*X-C 9*X^2)*p.derivative.derivative +
    C 2*(1+C (c-3)*X)*p.derivative + C c*p

private def euler (p : Polynomial ℝ) : Polynomial ℝ := X*p.derivative

private theorem coeff_euler (p : Polynomial ℝ) (j : ℕ) :
    (euler p).coeff j = j*p.coeff j := by
  cases j with
  | zero => simp [euler]
  | succ j => rw [euler, coeff_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]

private theorem momentEquation_euler (c : ℝ) (p : Polynomial ℝ) :
    X*momentEquation c p =
      C 2*euler (euler (euler p)) + X*(-(C 2*euler (euler (euler p))) -
      C 3*euler (euler p) + C (2*c-1)*euler p + C c*p) := by
  simp [momentEquation, euler, derivative_mul, C_ofNat]
  ring

private theorem momentEquation_of_recurrence (c : ℝ) (p : Polynomial ℝ)
    (h : ∀ j : ℕ, ((j:ℝ)+1)^3*p.coeff (j+1) +
      ((j:ℝ)+1/2)*(c-(j:ℝ)*(j+1))*p.coeff j = 0) :
    momentEquation c p = 0 := by
  apply mul_X_pow_eq_zero (n := 1)
  rw [pow_one, mul_comm, momentEquation_euler]
  ext j
  cases j with
  | zero => simp [coeff_euler]
  | succ k =>
    simp only [coeff_add, coeff_sub, coeff_neg, coeff_C_mul, coeff_X_mul, coeff_zero, coeff_euler,
      Nat.cast_add, Nat.cast_one]
    linear_combination 2*h k

private theorem squareEquation_comp (c : ℝ) (p : Polynomial ℝ) :
    squareEquation c (p.comp (C 4*weight)) =
      C 2*slope*(momentEquation c p).comp (C 4*weight) := by
  simp [squareEquation, momentEquation, slope, derivative_comp, derivative_mul, map_add, map_sub, map_mul, C_ofNat]
  ring

/-- The square is determined by the coefficients obtained from the shifted
Legendre coefficients by the arcsine moments. -/
theorem legendre_square_of_recurrence (n : ℕ) (p : Polynomial ℝ)
    (h0 : p.coeff 0 = 1)
    (h : ∀ j : ℕ, ((j:ℝ)+1)^3*p.coeff (j+1) +
      ((j:ℝ)+1/2)*((n:ℝ)*(n+1)-(j:ℝ)*(j+1))*p.coeff j = 0) :
    p.comp (C 4*(X-X^2)) = (shifted n)^2 := by
  apply squareEquation_unique (c := (n:ℝ)*(n+1))
  · change squareEquation _ (p.comp (C 4*weight)) = 0
    rw [squareEquation_comp, momentEquation_of_recurrence _ _ h, zero_comp, mul_zero]
  · rw [squareEquation_square,
      show sturm ((n:ℝ)*(n+1)) (shifted n) = 0 from shifted_sturm n]
    simp
  · rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_comp]
    have he : (C 4*(X-X^2) : Polynomial ℝ).eval 0 = 0 := by simp
    rw [he, ← coeff_zero_eq_eval_zero, h0, eval_pow, ← coeff_zero_eq_eval_zero, shifted_coeff]
    simp

end

end PersymmetricExtremals.Chains.SineContinuum
