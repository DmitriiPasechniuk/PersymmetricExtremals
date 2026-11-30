import PersymmetricExtremals.Chains.SineContinuum.ScalarPowerSeries

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

private def shiftCoefficients (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => a n

private theorem scalarPowerSeries_shift_summable (a : ℕ → ℝ) (x : ℝ)
    (ha : Summable (fun n => a n * x^n)) :
    Summable (fun n => shiftCoefficients a n * x^n) := by
  apply (summable_nat_add_iff 1).mp
  refine (ha.mul_left x).congr ?_
  intro n
  rw [shiftCoefficients, pow_succ]
  ring

private theorem scalarPowerSeries_shift (a : ℕ → ℝ) (x : ℝ)
    (ha : Summable (fun n => a n * x^n)) :
    x * scalarPowerSeries a x = scalarPowerSeries (shiftCoefficients a) x := by
  rw [scalarPowerSeries, scalarPowerSeries, ← tsum_mul_left,
    (scalarPowerSeries_shift_summable a x ha).tsum_eq_zero_add]
  simp only [shiftCoefficients, zero_mul, zero_add, pow_succ]
  apply tsum_congr
  intro n
  ring

private theorem scalarPowerSeries_add (a b : ℕ → ℝ) (x : ℝ)
    (ha : Summable (fun n => a n * x^n)) (hb : Summable (fun n => b n * x^n)) :
    scalarPowerSeries a x + scalarPowerSeries b x = scalarPowerSeries (fun n => a n + b n) x := by
  simp only [scalarPowerSeries, add_mul]
  exact (ha.tsum_add hb).symm

private theorem scalarPowerSeries_sub (a b : ℕ → ℝ) (x : ℝ)
    (ha : Summable (fun n => a n * x^n)) (hb : Summable (fun n => b n * x^n)) :
    scalarPowerSeries a x - scalarPowerSeries b x = scalarPowerSeries (fun n => a n - b n) x := by
  simp only [scalarPowerSeries, sub_mul]
  exact (ha.tsum_sub hb).symm

private theorem scalarPowerSeries_const_mul (a : ℕ → ℝ) (x c : ℝ) :
    c * scalarPowerSeries a x = scalarPowerSeries (fun n => c * a n) x := by
  simp only [scalarPowerSeries, mul_assoc, tsum_mul_left]

private theorem scalarPowerSeries_sum_summable (a b : ℕ → ℝ) (x : ℝ)
    (ha : Summable (fun n => a n * x^n)) (hb : Summable (fun n => b n * x^n)) :
    Summable (fun n => (a n + b n) * x^n) := by
  simpa only [add_mul] using ha.add hb

/-- The coefficient action of the hypergeometric differential operator at these parameters. -/
theorem scalarPowerSeries_hypergeometric_equation (a : ℕ → ℝ) (x : ℝ)
    (ha : Summable (fun n => a n * x^n))
    (h₁ : Summable (fun n => derivativeCoefficients a n * x^n))
    (h₂ : Summable (fun n => derivativeCoefficients (derivativeCoefficients a) n * x^n)) :
    x * (1 - x) * scalarPowerSeries (derivativeCoefficients (derivativeCoefficients a)) x +
      (1 - 2 * x) * scalarPowerSeries (derivativeCoefficients a) x -
      (1/4) * scalarPowerSeries a x =
    scalarPowerSeries (fun n =>
      ((n : ℝ)+1)^2 * a (n+1) - ((n : ℝ)+1/2)^2 * a n) x := by
  let b := derivativeCoefficients a
  let c := derivativeCoefficients b
  let p := fun n => shiftCoefficients c n + b n
  let q := fun n => shiftCoefficients (shiftCoefficients c) n + 2 * shiftCoefficients b n + (1/4)*a n
  have hc := scalarPowerSeries_shift_summable c x h₂
  have hbc := scalarPowerSeries_shift_summable b x h₁
  have hbc₂ : Summable (fun n => (2 * shiftCoefficients b n) * x^n) := by
    simpa only [mul_assoc] using hbc.mul_left 2
  have hcc := scalarPowerSeries_shift_summable (shiftCoefficients c) x hc
  have hap : Summable (fun n => p n * x^n) := scalarPowerSeries_sum_summable _ _ x hc h₁
  have haq : Summable (fun n => q n * x^n) := by
    apply scalarPowerSeries_sum_summable _ _ x (scalarPowerSeries_sum_summable _ _ x hcc hbc₂)
    simpa only [mul_assoc] using ha.mul_left (1/4)
  have hp : x * scalarPowerSeries c x + scalarPowerSeries b x = scalarPowerSeries p x := by
    rw [scalarPowerSeries_shift c x h₂]
    exact scalarPowerSeries_add _ _ x hc h₁
  have hq : x * (x * scalarPowerSeries c x) + 2 * (x * scalarPowerSeries b x) +
      (1/4) * scalarPowerSeries a x = scalarPowerSeries q x := by
    rw [scalarPowerSeries_shift c x h₂, scalarPowerSeries_shift (shiftCoefficients c) x hc,
      scalarPowerSeries_shift b x h₁,
      scalarPowerSeries_const_mul _ _ 2, scalarPowerSeries_const_mul _ _ (1/4)]
    rw [scalarPowerSeries_add _ _ x hcc hbc₂]
    apply scalarPowerSeries_add _ _ x (scalarPowerSeries_sum_summable _ _ x hcc hbc₂)
    simpa only [mul_assoc] using ha.mul_left (1/4)
  calc
    _ = (x * scalarPowerSeries c x + scalarPowerSeries b x) -
        (x * (x * scalarPowerSeries c x) + 2 * (x * scalarPowerSeries b x) +
          (1/4) * scalarPowerSeries a x) := by dsimp only [b, c]; ring
    _ = scalarPowerSeries (fun n => p n - q n) x := by
      rw [hp, hq, scalarPowerSeries_sub _ _ x hap haq]
    _ = _ := by
      congr 1
      funext n
      cases n with
      | zero => norm_num [p, q, b, c, shiftCoefficients, derivativeCoefficients]
      | succ n =>
        cases n with
        | zero => norm_num [p, q, b, c, shiftCoefficients, derivativeCoefficients]; ring
        | succ n =>
          simp only [p, q, b, c, shiftCoefficients, derivativeCoefficients, Nat.cast_succ]
          ring

theorem scalarPowerSeries_logarithmic_rhs (a : ℕ → ℝ) (x : ℝ)
    (ha : Summable (fun n => a n * x^n))
    (h₁ : Summable (fun n => derivativeCoefficients a n * x^n)) :
    scalarPowerSeries (fun n => 2*(n+1)*a (n+1) - (2*n+1)*a n) x =
      2 * (1-x) * scalarPowerSeries (derivativeCoefficients a) x - scalarPowerSeries a x := by
  let b := derivativeCoefficients a
  have hb := scalarPowerSeries_shift_summable b x h₁
  have h₂ : Summable (fun n => (b n - shiftCoefficients b n) * x^n) := by
    simpa only [sub_mul] using h₁.sub hb
  have h₃ : Summable (fun n => (2*(b n - shiftCoefficients b n)) * x^n) := by
    simpa only [mul_assoc] using h₂.mul_left 2
  symm
  calc
    _ = 2 * (scalarPowerSeries b x - x * scalarPowerSeries b x) - scalarPowerSeries a x := by
      dsimp only [b]
      ring
    _ = scalarPowerSeries (fun n => 2*(b n - shiftCoefficients b n) - a n) x := by
      rw [scalarPowerSeries_shift b x h₁, scalarPowerSeries_sub _ _ x h₁ hb,
        scalarPowerSeries_const_mul, scalarPowerSeries_sub _ _ x h₃ ha]
    _ = _ := by
      congr 1
      funext n
      cases n with
      | zero => simp [b, derivativeCoefficients, shiftCoefficients]
      | succ n => simp only [b, derivativeCoefficients, shiftCoefficients, Nat.cast_succ]; ring

end
end PersymmetricExtremals.Chains.SineContinuum
