import PersymmetricExtremals.Chains.SineContinuum.NomePowerSeries
import PersymmetricExtremals.Chains.SineContinuum.AxisNomeRegularity
import PersymmetricExtremals.Chains.SineContinuum.ThetaArticle

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open PowerSeries Real Set Filter
open scoped Topology Classical

/-- The coefficient mask of a set of natural exponents, with a specified weight
on each exponent in the set. -/
def exponentPowerSeries (e : ℕ → ℕ) (w : ℕ → ℝ) : PowerSeries ℝ :=
  mk (fun n => if n ∈ Set.range e then w n else 0)

@[simp] theorem coeff_exponentPowerSeries (e : ℕ → ℕ) (w : ℕ → ℝ) (n : ℕ) :
    coeff n (exponentPowerSeries e w) = if n ∈ Set.range e then w n else 0 := by
  simp [exponentPowerSeries]

theorem exponentPowerSeries_bound (e : ℕ → ℕ) (w : ℕ → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hw : ∀ n : ℕ, ‖w n‖ ≤ b) :
    PolynomialCoefficientBound (exponentPowerSeries e w) := by
  apply polynomialCoefficientBound_of_bounded hb
  intro n
  rw [coeff_exponentPowerSeries]
  split
  · exact hw n
  · rwa [norm_zero]

theorem exponentPowerSeries_eval {e : ℕ → ℕ} (he : Function.Injective e)
    (w : ℕ → ℝ) (q : ℝ) :
    nomeSeriesEval (exponentPowerSeries e w) q = ∑' n : ℕ, w (e n) * q^(e n) := by
  let f (n : ℕ) := (if n ∈ Set.range e then w n else 0) * q^n
  have hs : Function.support f ⊆ Set.range e := by
    intro n hn
    by_contra h
    exact hn (by dsimp only [f]; rw [ite_eq_right h, zero_mul])
  change ∑' n : ℕ, coeff n (exponentPowerSeries e w) * q^n = _
  simp only [coeff_exponentPowerSeries]
  change (∑' n : ℕ, f n) = _
  rw [← tsum_subtype_eq_of_support_subset hs, ← (Equiv.ofInjective e he).tsum_eq]
  apply tsum_congr
  intro n
  change f (e n) = _
  simp [f]

def sigmaSeries : PowerSeries ℝ := exponentPowerSeries (fun n => n*(n+1)) (fun _ => 1)

def thetaThreeSeries : PowerSeries ℝ :=
  C 1 + C 2 * exponentPowerSeries (fun n => (n+1)^2) (fun _ => 1)

def thetaFourSeries : PowerSeries ℝ :=
  C 1 + C 2 * exponentPowerSeries (fun n => (n+1)^2) (fun n => (-1 : ℝ)^n)

def thetaTwoFourthSeries : PowerSeries ℝ := C 16 * X * sigmaSeries^4

def tauSeries : PowerSeries ℝ := sigmaSeries^2 * thetaThreeSeries^2

def chiSeries : PowerSeries ℝ := tauSeries + C 2 * nomeSeriesEuler tauSeries

theorem sigmaSeries_bound : PolynomialCoefficientBound sigmaSeries :=
  exponentPowerSeries_bound _ _ zero_le_one (by simp)

private theorem squaresSeries_bound : PolynomialCoefficientBound
    (exponentPowerSeries (fun n => (n+1)^2) (fun _ => 1)) :=
  exponentPowerSeries_bound _ _ zero_le_one (by simp)

private theorem signedSquaresSeries_bound : PolynomialCoefficientBound
    (exponentPowerSeries (fun n => (n+1)^2) (fun n => (-1 : ℝ)^n)) :=
  exponentPowerSeries_bound _ _ zero_le_one (by simp [norm_pow])

theorem thetaThreeSeries_bound : PolynomialCoefficientBound thetaThreeSeries :=
  (polynomialCoefficientBound_C 1).add ((polynomialCoefficientBound_C 2).mul squaresSeries_bound)

theorem thetaFourSeries_bound : PolynomialCoefficientBound thetaFourSeries :=
  (polynomialCoefficientBound_C 1).add ((polynomialCoefficientBound_C 2).mul signedSquaresSeries_bound)

theorem thetaTwoFourthSeries_bound : PolynomialCoefficientBound thetaTwoFourthSeries :=
  ((polynomialCoefficientBound_C 16).mul polynomialCoefficientBound_X).mul (sigmaSeries_bound.pow 4)

theorem tauSeries_bound : PolynomialCoefficientBound tauSeries :=
  (sigmaSeries_bound.pow 2).mul (thetaThreeSeries_bound.pow 2)

theorem chiSeries_bound : PolynomialCoefficientBound chiSeries :=
  tauSeries_bound.add ((polynomialCoefficientBound_C 2).mul tauSeries_bound.euler)

private theorem triangularExponent_injective : Function.Injective (fun n : ℕ => n*(n+1)) := by
  apply StrictMono.injective
  intro a b hab
  dsimp
  nlinarith

private theorem squareExponent_injective : Function.Injective (fun n : ℕ => (n+1)^2) := by
  apply StrictMono.injective
  intro a b hab
  dsimp
  nlinarith

theorem sigmaSeries_eval (q : ℝ) : nomeSeriesEval sigmaSeries q = sigma₁ q := by
  rw [sigmaSeries, exponentPowerSeries_eval triangularExponent_injective, sigma₁]
  simp only [one_mul]

private theorem realNome_exponent {q : ℝ} (hq : 0 < q) :
    exp (-π * (-log q/π)) = q := by
  rw [show -π * (-log q/π) = log q by field_simp [pi_ne_zero], exp_log hq]

theorem thetaThreeNome_series {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    thetaThreeNome q = 1 + 2 * ∑' n : ℕ, q^((n+1)^2) := by
  let v := -log q/π
  have hv : 0 < v := div_pos (neg_pos.mpr (log_neg hq.1 hq.2)) pi_pos
  have hvi : 0 < (((v : ℂ) * Complex.I).im) := by simpa using hv
  apply Complex.ofReal_injective
  change (thetaThree v : ℂ) = _
  rw [thetaThree_eq_jacobiTheta, jacobiTheta_eq_tsum_nat hvi,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_tsum]
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat]
  congr 2
  apply tsum_congr
  intro n
  rw [← realNome_exponent hq.1, ← exp_nat_mul, Complex.ofReal_exp]
  congr 1
  change _ = (((((n+1)^2 : ℕ) : ℝ) * (-π * v) : ℝ) : ℂ)
  push_cast
  linear_combination (Real.pi : ℂ) * ((n : ℂ)+1)^2 * (v : ℂ) * Complex.I_sq

theorem thetaThreeSeries_eval {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval thetaThreeSeries q = thetaThreeNome q := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  rw [thetaThreeSeries, nomeSeriesEval_add (polynomialCoefficientBound_C 1)
      ((polynomialCoefficientBound_C 2).mul squaresSeries_bound) h,
    nomeSeriesEval_mul (polynomialCoefficientBound_C 2) squaresSeries_bound h,
    nomeSeriesEval_C, nomeSeriesEval_C, exponentPowerSeries_eval squareExponent_injective,
    thetaThreeNome_series hq]
  simp only [one_mul]

theorem thetaFourNome_series {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    thetaFourNome q = sigma₂ q := by
  unfold thetaFourNome
  have hv : 0 < -log q/π := div_pos (neg_pos.mpr (log_neg hq.1 hq.2)) pi_pos
  rw [thetaFour_sigma₂ hv, realNome_exponent hq.1]

theorem thetaFourSeries_eval {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval thetaFourSeries q = thetaFourNome q := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  rw [thetaFourSeries, nomeSeriesEval_add (polynomialCoefficientBound_C 1)
      ((polynomialCoefficientBound_C 2).mul signedSquaresSeries_bound) h,
    nomeSeriesEval_mul (polynomialCoefficientBound_C 2) signedSquaresSeries_bound h,
    nomeSeriesEval_C, nomeSeriesEval_C, exponentPowerSeries_eval squareExponent_injective,
    thetaFourNome_series hq, sigma₂]
  congr 2
  apply tsum_congr
  intro n
  rw [neg_one_pow_congr (Nat.even_pow' (by decide : 2 ≠ 0))]

theorem thetaTwoFourthSeries_eval {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval thetaTwoFourthSeries q = thetaTwoNome q ^4 := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have hv : 0 < -log q/π := div_pos (neg_pos.mpr (log_neg hq.1 hq.2)) pi_pos
  have h4 : exp (-π * (-log q/π) / 4)^4 = q := by
    rw [← exp_nat_mul, Nat.cast_ofNat, show (4 : ℝ) * (-π * (-log q/π) / 4) = -π * (-log q/π) by ring,
      realNome_exponent hq.1]
  rw [thetaTwoFourthSeries, nomeSeriesEval_mul
      ((polynomialCoefficientBound_C 16).mul polynomialCoefficientBound_X) (sigmaSeries_bound.pow 4) h,
    nomeSeriesEval_mul (polynomialCoefficientBound_C 16) polynomialCoefficientBound_X h,
    nomeSeriesEval_C, nomeSeriesEval_X, nomeSeriesEval_pow sigmaSeries_bound h, sigmaSeries_eval,
    thetaTwoNome, thetaTwo_sigma₁ hv, realNome_exponent hq.1, mul_pow, mul_pow, h4]
  norm_num

theorem tauSeries_eval {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval tauSeries q = nomeTau q := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  rw [tauSeries, nomeSeriesEval_mul (sigmaSeries_bound.pow 2) (thetaThreeSeries_bound.pow 2) h,
    nomeSeriesEval_pow sigmaSeries_bound h, nomeSeriesEval_pow thetaThreeSeries_bound h,
    sigmaSeries_eval, thetaThreeSeries_eval hq, nomeTau]

theorem chiSeries_eval {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval chiSeries q = nomeChi q := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have he : nomeSeriesEval tauSeries =ᶠ[𝓝 q] nomeTau :=
    (show ∀ᶠ p in 𝓝 q, p ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhds hq.1 hq.2).mono
      fun _ hp => tauSeries_eval hp
  rw [chiSeries, nomeSeriesEval_add tauSeries_bound
      ((polynomialCoefficientBound_C 2).mul tauSeries_bound.euler) h,
    nomeSeriesEval_mul (polynomialCoefficientBound_C 2) tauSeries_bound.euler h,
    nomeSeriesEval_C, tauSeries_eval hq, nomeSeriesEval_euler tauSeries_bound h, he.deriv_eq]
  rfl

theorem sigma_nome_upper {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    sigma₁ q ≤ (1 - q^2)⁻¹ := by
  have h2 : q^2 < 1 := by nlinarith [sq_nonneg (q-1)]
  have hs := summable_geometric_of_lt_one (sq_nonneg q) h2
  rw [← tsum_geometric_of_lt_one (sq_nonneg q) h2]
  exact (sigma₁_summable hq hq1).tsum_le_tsum
    (fun n => by
      rw [← pow_mul]
      apply pow_le_pow_of_le_one hq hq1.le
      cases n with
      | zero => simp
      | succ n => rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)) hs

end
end PersymmetricExtremals.Chains.SineContinuum
