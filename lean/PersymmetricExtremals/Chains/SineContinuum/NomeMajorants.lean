import PersymmetricExtremals.Chains.SineContinuum.NomeThetaSeries

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open PowerSeries Real Set Filter
open scoped Topology Classical

/-- A coefficientwise majorant bounds the absolute value of each coefficient. -/
def CoefficientMajorant (f g : PowerSeries ℝ) : Prop :=
  ∀ n : ℕ, |coeff n f| ≤ coeff n g

theorem CoefficientMajorant.nonneg {f g : PowerSeries ℝ} (h : CoefficientMajorant f g)
    (n : ℕ) : 0 ≤ coeff n g := (abs_nonneg _).trans (h n)

theorem CoefficientMajorant.of_nonnegative {f : PowerSeries ℝ} (h : ∀ n, 0 ≤ coeff n f) :
    CoefficientMajorant f f :=
  fun n => (abs_of_nonneg (h n)).le

theorem CoefficientMajorant.add {f g f' g' : PowerSeries ℝ}
    (hf : CoefficientMajorant f f') (hg : CoefficientMajorant g g') :
    CoefficientMajorant (f+g) (f'+g') := by
  intro n
  simp only [map_add]
  exact (abs_add_le _ _).trans (add_le_add (hf n) (hg n))

theorem CoefficientMajorant.mul {f g f' g' : PowerSeries ℝ}
    (hf : CoefficientMajorant f f') (hg : CoefficientMajorant g g') :
    CoefficientMajorant (f*g) (f'*g') := by
  intro n
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro p _
  rw [abs_mul]
  exact mul_le_mul (hf _) (hg _) (abs_nonneg _) (hf.nonneg _)

theorem CoefficientMajorant.C {c : ℝ} (hc : 0 ≤ c) :
    CoefficientMajorant (C c) (C c) := by
  intro n
  by_cases h : n = 0 <;> simp [coeff_C, h, abs_of_nonneg hc]

theorem CoefficientMajorant.X : CoefficientMajorant (X : PowerSeries ℝ) X := by
  intro n
  by_cases h : n = 1 <;> simp [coeff_X, h]

theorem CoefficientMajorant.pow {f g : PowerSeries ℝ} (h : CoefficientMajorant f g)
    (k : ℕ) : CoefficientMajorant (f^k) (g^k) := by
  induction k with
  | zero => simpa only [pow_zero, map_one] using CoefficientMajorant.C (c := 1) zero_le_one
  | succ k hk => simpa only [pow_succ] using hk.mul h

theorem CoefficientMajorant.euler {f g : PowerSeries ℝ} (h : CoefficientMajorant f g) :
    CoefficientMajorant (nomeSeriesEuler f) (nomeSeriesEuler g) := by
  intro n
  rw [coeff_nomeSeriesEuler, coeff_nomeSeriesEuler, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
  exact mul_le_mul_of_nonneg_left (h n) (by positivity)

theorem sigmaSeries_nonneg (n : ℕ) : 0 ≤ coeff n sigmaSeries := by
  unfold sigmaSeries
  rw [coeff_exponentPowerSeries]
  split <;> norm_num

theorem thetaThreeSeries_nonneg (n : ℕ) : 0 ≤ coeff n thetaThreeSeries := by
  unfold thetaThreeSeries
  simp only [map_add, coeff_C_mul, coeff_C, coeff_exponentPowerSeries]
  split <;> split <;> norm_num

theorem thetaFourSeries_majorant : CoefficientMajorant thetaFourSeries thetaThreeSeries := by
  unfold thetaFourSeries thetaThreeSeries
  refine (CoefficientMajorant.C zero_le_one).add ((CoefficientMajorant.C (by norm_num)).mul ?_)
  intro n
  simp only [coeff_exponentPowerSeries]
  split
  · simp [abs_pow]
  · simp

theorem tauSeries_nonneg (n : ℕ) : 0 ≤ coeff n tauSeries := by
  have hs := (CoefficientMajorant.of_nonnegative sigmaSeries_nonneg).pow 2
  have ht := (CoefficientMajorant.of_nonnegative thetaThreeSeries_nonneg).pow 2
  exact (hs.mul ht).nonneg n

theorem chiSeries_nonneg (n : ℕ) : 0 ≤ coeff n chiSeries := by
  have h := CoefficientMajorant.of_nonnegative tauSeries_nonneg
  exact (h.add ((CoefficientMajorant.C (by norm_num)).mul h.euler)).nonneg n

theorem thetaTwoFourthSeries_nonneg (n : ℕ) : 0 ≤ coeff n thetaTwoFourthSeries := by
  have hs := (CoefficientMajorant.of_nonnegative sigmaSeries_nonneg).pow 4
  exact (((CoefficientMajorant.C (by norm_num)).mul CoefficientMajorant.X).mul hs).nonneg n

theorem nomeSeriesEval_mono {f g : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    (hg : PolynomialCoefficientBound g) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ n, coeff n f ≤ coeff n g) : nomeSeriesEval f q ≤ nomeSeriesEval g q := by
  have hq' : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq]
  exact (nomeSeries_summable hf hq').tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_right (h n) (by positivity)) (nomeSeries_summable hg hq')

def nomeSeriesTail (f : PowerSeries ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  ∑' n : ℕ, coeff (n+k) f * q^(n+k)

theorem nomeSeriesEval_split {f : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    {q : ℝ} (hq : ‖q‖ < 1) (k : ℕ) :
    (∑ n ∈ Finset.range k, coeff n f * q^n) + nomeSeriesTail f k q = nomeSeriesEval f q :=
  (nomeSeries_summable hf hq).sum_add_tsum_nat_add k

theorem nomeSeriesTail_one {f : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    {q : ℝ} (hq : ‖q‖ < 1) :
    nomeSeriesTail f 1 q = nomeSeriesEval f q - coeff 0 f := by
  have h := nomeSeriesEval_split hf hq 1
  simpa only [Finset.sum_range_one, pow_zero, mul_one, eq_sub_iff_add_eq, add_comm] using h

theorem nomeSeriesTail_three {f : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    {q : ℝ} (hq : ‖q‖ < 1) :
    nomeSeriesTail f 3 q = nomeSeriesEval f q - (coeff 0 f + coeff 1 f * q + coeff 2 f * q^2) := by
  have h := nomeSeriesEval_split hf hq 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, mul_one] at h
  linarith

theorem nomeSeriesTail_nonneg {f : PowerSeries ℝ} (hf : ∀ n, 0 ≤ coeff n f)
    (k : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ nomeSeriesTail f k q :=
  tsum_nonneg (fun n => mul_nonneg (hf (n+k)) (pow_nonneg hq _))

private theorem scale_shift_power {q q₀ : ℝ} (hq : 0 ≤ q) (hq₀ : 0 < q₀)
    (hle : q ≤ q₀) (n k : ℕ) :
    q^(n+k) ≤ (q/q₀)^k * q₀^(n+k) := by
  calc
    q^(n+k) = q^n * q^k := pow_add _ _ _
    _ ≤ q₀^n * q^k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hle n) (by positivity)
    _ = _ := by rw [pow_add, div_pow]; field_simp [pow_ne_zero k hq₀.ne']

/-- The first part of the tail estimate in B.5, for any truncation index. -/
theorem nomeSeriesTail_le {f g : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    (hg : PolynomialCoefficientBound g) (h : CoefficientMajorant f g)
    {q q₀ : ℝ} (hq : 0 ≤ q) (hq₀ : 0 < q₀) (hq₁ : q₀ < 1) (hle : q ≤ q₀) (k : ℕ) :
    |nomeSeriesTail f k q| ≤ (q/q₀)^k * nomeSeriesTail g k q₀ := by
  have hfq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq]; exact hle.trans_lt hq₁
  have hgq : ‖q₀‖ < 1 := by rwa [Real.norm_of_nonneg hq₀.le]
  have hf' := (summable_nat_add_iff k).mpr (nomeSeries_summable_norm hf hfq)
  have hg' := (summable_nat_add_iff k).mpr (nomeSeries_summable hg hgq)
  unfold nomeSeriesTail
  rw [← Real.norm_eq_abs, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hf').trans (hf'.tsum_le_tsum ?_ (hg'.mul_left _))
  intro n
  change ‖coeff (n+k) f * q^(n+k)‖ ≤ (q/q₀)^k * (coeff (n+k) g * q₀^(n+k))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq _)]
  rw [← mul_left_comm (coeff (n+k) g)]
  exact mul_le_mul (h _) (scale_shift_power hq hq₀ hle n k)
    (pow_nonneg hq _) (h.nonneg _)

private theorem nat_succ_le_two_pow (n : ℕ) : (n : ℝ)+1 ≤ (2 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n hn =>
    rw [Nat.cast_succ, pow_succ]
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    linarith

private theorem euler_power_le {q q₀ : ℝ} (hq : 0 ≤ q) (hq₀ : 0 < q₀)
    (hle : q ≤ q₀/2) (n : ℕ) :
    ((n : ℝ)+1)*q^(n+1) ≤ (q/q₀)*q₀^(n+1) := by
  have h₂ : 0 ≤ 2*q := by positivity
  have h₃ : 2*q ≤ q₀ := by linarith
  calc
    _ = ((n : ℝ)+1)*q^n*q := by rw [pow_succ]; ring
    _ ≤ (2:ℝ)^n*q^n*q := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (nat_succ_le_two_pow n) (by positivity)) hq
    _ = (2*q)^n*q := by rw [mul_pow]
    _ ≤ q₀^n*q := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₂ h₃ n) hq
    _ = _ := by rw [pow_succ]; field_simp [hq₀.ne']

theorem nomeSeriesEuler_le {f g : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    (hg : PolynomialCoefficientBound g) (h : CoefficientMajorant f g)
    {q q₀ : ℝ} (hq : 0 ≤ q) (hq₀ : 0 < q₀) (hq₁ : q₀ < 1) (hle : q ≤ q₀/2) :
    |nomeSeriesEval (nomeSeriesEuler f) q| ≤ (q/q₀) * nomeSeriesTail g 1 q₀ := by
  have hq' : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq]; linarith
  have hq₀' : ‖q₀‖ < 1 := by rwa [Real.norm_of_nonneg hq₀.le]
  have hf' := (summable_nat_add_iff 1).mpr (nomeSeries_summable_norm hf.euler hq')
  have hg' := (summable_nat_add_iff 1).mpr (nomeSeries_summable hg hq₀')
  have hh : coeff 0 (nomeSeriesEuler f) = 0 := by simp
  have H := nomeSeriesTail_one hf.euler hq'
  rw [hh, sub_zero] at H
  rw [← H, ← Real.norm_eq_abs]
  unfold nomeSeriesTail
  rw [← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hf').trans (hf'.tsum_le_tsum ?_ (hg'.mul_left _))
  intro n
  change ‖coeff (n+1) (nomeSeriesEuler f) * q^(n+1)‖ ≤
    (q/q₀) * (coeff (n+1) g * q₀^(n+1))
  rw [Real.norm_eq_abs, coeff_nomeSeriesEuler, abs_mul, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ ((n+1 : ℕ) : ℝ)), abs_of_nonneg (pow_nonneg hq _), Nat.cast_succ, mul_comm ((n : ℝ)+1),
    mul_assoc, ← mul_left_comm (coeff (n+1) g)]
  exact mul_le_mul (h _) (euler_power_le hq hq₀ hle n) (by positivity) (h.nonneg _)

end
end PersymmetricExtremals.Chains.SineContinuum
