import PersymmetricExtremals.Chains.SineContinuum.ScalarPowerSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Basic

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open PowerSeries

/-- A polynomial bound on the coefficients suffices for evaluation and termwise
differentiation at every real argument of absolute value less than one. -/
def PolynomialCoefficientBound (f : PowerSeries ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ n : ℕ, ‖coeff n f‖ ≤ C * ((n : ℝ)+1)^d

def nomeSeriesEval (f : PowerSeries ℝ) : ℝ → ℝ :=
  scalarPowerSeries (fun n => coeff n f)

def nomeSeriesEuler (f : PowerSeries ℝ) : PowerSeries ℝ :=
  mk (fun n => (n : ℝ) * coeff n f)

@[simp] theorem coeff_nomeSeriesEuler (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (nomeSeriesEuler f) = (n : ℝ) * coeff n f := by simp [nomeSeriesEuler]

theorem polynomialCoefficientBound_of_bounded {f : PowerSeries ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n : ℕ, ‖coeff n f‖ ≤ C) : PolynomialCoefficientBound f :=
  ⟨C, hC, 0, by simpa only [pow_zero, mul_one] using hf⟩

theorem polynomialCoefficientBound_C (c : ℝ) :
    PolynomialCoefficientBound (C c) := by
  apply polynomialCoefficientBound_of_bounded (norm_nonneg c)
  intro n
  by_cases h : n = 0 <;> simp [coeff_C, h]

theorem polynomialCoefficientBound_X : PolynomialCoefficientBound (X : PowerSeries ℝ) := by
  apply polynomialCoefficientBound_of_bounded zero_le_one
  intro n
  by_cases h : n = 1 <;> simp [coeff_X, h]

theorem PolynomialCoefficientBound.add {f g : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    (hg : PolynomialCoefficientBound g) : PolynomialCoefficientBound (f + g) := by
  obtain ⟨a, ha, d, hf⟩ := hf
  obtain ⟨b, hb, e, hg⟩ := hg
  refine ⟨a+b, add_nonneg ha hb, max d e, fun n => ?_⟩
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    ‖coeff n (f + g)‖ ≤ ‖coeff n f‖ + ‖coeff n g‖ := by
      rw [map_add]; exact norm_add_le _ _
    _ ≤ a * ((n : ℝ)+1)^d + b * ((n : ℝ)+1)^e := add_le_add (hf n) (hg n)
    _ ≤ a * ((n : ℝ)+1)^max d e + b * ((n : ℝ)+1)^max d e :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (le_max_left _ _)) ha)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (le_max_right _ _)) hb)
    _ = _ := by ring

theorem PolynomialCoefficientBound.mul {f g : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    (hg : PolynomialCoefficientBound g) : PolynomialCoefficientBound (f*g) := by
  obtain ⟨a, ha, d, hf⟩ := hf
  obtain ⟨b, hb, e, hg⟩ := hg
  refine ⟨a*b, mul_nonneg ha hb, d+e+1, fun n => ?_⟩
  rw [coeff_mul, pow_succ, pow_add]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ Finset.antidiagonal n, a * ((n : ℝ)+1)^d * (b * ((n : ℝ)+1)^e) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpn := Finset.mem_antidiagonal.mp hp
      have h₁ : ((p.1 : ℕ) : ℝ)+1 ≤ (n : ℝ)+1 := by
        have h : (p.1 : ℝ) ≤ n := by exact_mod_cast (show p.1 ≤ n by omega)
        linarith
      have h₂ : ((p.2 : ℕ) : ℝ)+1 ≤ (n : ℝ)+1 := by
        have h : (p.2 : ℝ) ≤ n := by exact_mod_cast (show p.2 ≤ n by omega)
        linarith
      rw [norm_mul]
      exact mul_le_mul ((hf _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h₁ d) ha))
        ((hg _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ e) hb))
        (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

theorem PolynomialCoefficientBound.pow {f : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    (k : ℕ) : PolynomialCoefficientBound (f^k) := by
  induction k with
  | zero => simpa using polynomialCoefficientBound_C (1 : ℝ)
  | succ k hk => rw [pow_succ]; exact hk.mul hf

theorem PolynomialCoefficientBound.euler {f : PowerSeries ℝ} (hf : PolynomialCoefficientBound f) :
    PolynomialCoefficientBound (nomeSeriesEuler f) := by
  obtain ⟨a, ha, d, hf⟩ := hf
  refine ⟨a, ha, d+1, fun n => ?_⟩
  rw [coeff_nomeSeriesEuler, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
  calc
    _ ≤ ((n : ℝ)+1) * (a * ((n : ℝ)+1)^d) :=
      mul_le_mul (by linarith) (hf n) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem nomeSeries_summable {f : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    {q : ℝ} (hq : ‖q‖ < 1) : Summable (fun n : ℕ => coeff n f * q^n) := by
  obtain ⟨a, _, d, hf⟩ := hf
  let r : ℝ := (‖q‖+1)/2
  exact scalarPowerSeries_summable _ a d hf (r := r)
    (by change 0 < (‖q‖+1)/2; positivity)
    (by change (‖q‖+1)/2 < 1; linarith only [hq])
    (by change ‖q‖ ≤ (‖q‖+1)/2; linarith only [hq])

theorem nomeSeries_summable_norm {f : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    {q : ℝ} (hq : ‖q‖ < 1) : Summable (fun n : ℕ => ‖coeff n f * q^n‖) := by
  obtain ⟨a, ha, d, hf⟩ := hf
  have h : PolynomialCoefficientBound (mk (fun n => ‖coeff n f‖)) :=
    ⟨a, ha, d, fun n => by simpa only [coeff_mk, Real.norm_of_nonneg (norm_nonneg _)] using hf n⟩
  simpa only [norm_mul, norm_pow, coeff_mk] using
    nomeSeries_summable h (q := ‖q‖) (by rwa [Real.norm_of_nonneg (norm_nonneg q)])

@[simp] theorem nomeSeriesEval_C (a q : ℝ) : nomeSeriesEval (C a) q = a := by
  unfold nomeSeriesEval scalarPowerSeries
  rw [tsum_eq_single 0]
  · simp [coeff_C]
  · intro n hn; simp [coeff_C, hn]

@[simp] theorem nomeSeriesEval_X (q : ℝ) : nomeSeriesEval (X : PowerSeries ℝ) q = q := by
  unfold nomeSeriesEval scalarPowerSeries
  rw [tsum_eq_single 1]
  · simp
  · intro n hn; simp [coeff_X, hn]

theorem nomeSeriesEval_add {f g : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    (hg : PolynomialCoefficientBound g) {q : ℝ} (hq : ‖q‖ < 1) :
    nomeSeriesEval (f+g) q = nomeSeriesEval f q + nomeSeriesEval g q := by
  simp only [nomeSeriesEval, scalarPowerSeries, map_add, add_mul]
  exact (nomeSeries_summable hf hq).tsum_add (nomeSeries_summable hg hq)

theorem nomeSeriesEval_mul {f g : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    (hg : PolynomialCoefficientBound g) {q : ℝ} (hq : ‖q‖ < 1) :
    nomeSeriesEval (f*g) q = nomeSeriesEval f q * nomeSeriesEval g q := by
  unfold nomeSeriesEval scalarPowerSeries
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (nomeSeries_summable_norm hf hq) (nomeSeries_summable_norm hg hq)]
  apply tsum_congr
  intro n
  change coeff n (f*g) * q^n = _
  rw [coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  nth_rw 1 [← Finset.mem_antidiagonal.mp hp]
  rw [pow_add]
  ring

theorem nomeSeriesEval_pow {f : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    {q : ℝ} (hq : ‖q‖ < 1) (k : ℕ) : nomeSeriesEval (f^k) q = (nomeSeriesEval f q)^k := by
  induction k with
  | zero => simpa only [pow_zero, map_one] using nomeSeriesEval_C 1 q
  | succ k hk => rw [pow_succ, nomeSeriesEval_mul (hf.pow k) hf hq, hk, pow_succ]

theorem nomeSeriesEval_euler {f : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    {q : ℝ} (hq : ‖q‖ < 1) :
    nomeSeriesEval (nomeSeriesEuler f) q = q * deriv (nomeSeriesEval f) q := by
  obtain ⟨a, ha, d, h⟩ := hf
  have hD := scalarPowerSeries_hasDerivAt (fun n => coeff n f) a d ha h hq
  change nomeSeriesEval (nomeSeriesEuler f) q = q * deriv (scalarPowerSeries (fun n => coeff n f)) q
  rw [hD.deriv]
  unfold nomeSeriesEval scalarPowerSeries
  rw [← tsum_mul_left, (nomeSeries_summable (PolynomialCoefficientBound.euler ⟨a, ha, d, h⟩)
    hq).tsum_eq_zero_add]
  simp only [coeff_nomeSeriesEuler, Nat.cast_zero, zero_mul, zero_add]
  apply tsum_congr
  intro n
  rw [pow_succ]
  unfold derivativeCoefficients
  push_cast
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
