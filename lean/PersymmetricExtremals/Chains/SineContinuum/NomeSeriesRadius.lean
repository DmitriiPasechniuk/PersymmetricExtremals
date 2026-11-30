import PersymmetricExtremals.Chains.SineContinuum.NomeMajorants

namespace PersymmetricExtremals.Chains.SineContinuum

open PowerSeries

noncomputable section

private theorem abs_tsum_le_of_bound {a b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ n, |a n| ≤ b n) : |∑' n, a n| ≤ ∑' n, b n := by
  have h' (n : ℕ) : ‖a n‖ ≤ b n := by simpa only [Real.norm_eq_abs] using h n
  have ha : Summable (fun n => ‖a n‖) :=
    hb.of_nonneg_of_le (fun n => norm_nonneg _) h'
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum h' hb)

private theorem nomeSeries_summable_at {f g : PowerSeries ℝ} (h : CoefficientMajorant f g)
    {q q₀ : ℝ} (hq : 0 ≤ q) (hle : q ≤ q₀)
    (hg : Summable (fun n : ℕ => coeff n g * q₀^n)) :
    Summable (fun n : ℕ => coeff n f * q^n) := by
  apply Summable.of_norm_bounded hg
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq _)]
  exact mul_le_mul (h n) (pow_le_pow_left₀ hq hle n) (pow_nonneg hq _) (h.nonneg n)

private theorem nomeSeriesTail_le_at {f g : PowerSeries ℝ} (h : CoefficientMajorant f g)
    {q q₀ : ℝ} (hq : 0 ≤ q) (hq₀ : 0 < q₀) (hle : q ≤ q₀)
    (hg : Summable (fun n : ℕ => coeff n g * q₀^n)) (k : ℕ) :
    |nomeSeriesTail f k q| ≤ (q/q₀)^k * nomeSeriesTail g k q₀ := by
  have hg' := (summable_nat_add_iff k).mpr hg
  unfold nomeSeriesTail
  rw [← tsum_mul_left]
  apply abs_tsum_le_of_bound (hg'.mul_left _)
  intro n
  rw [abs_mul, abs_of_nonneg (pow_nonneg hq _), pow_add q]
  calc
    _ ≤ coeff (n+k) g * (q₀^n * q^k) :=
      mul_le_mul (h _) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hle n)
        (pow_nonneg hq k)) (by positivity) (h.nonneg _)
    _ = _ := by
      rw [div_pow, pow_add q₀]
      field_simp [pow_ne_zero k hq₀.ne']

private theorem nomeSeriesEval_rescale_div (f : PowerSeries ℝ) (q : ℝ)
    {q₀ : ℝ} (hq₀ : q₀ ≠ 0) :
    nomeSeriesEval (rescale q₀ f) (q/q₀) = nomeSeriesEval f q := by
  apply tsum_congr
  intro n
  change coeff n (rescale q₀ f) * (q/q₀)^n = coeff n f * q^n
  rw [coeff_rescale, div_pow]
  field_simp [pow_ne_zero n hq₀]

private theorem nomeSeriesEuler_rescale (f : PowerSeries ℝ) (q₀ : ℝ) :
    nomeSeriesEuler (rescale q₀ f) = rescale q₀ (nomeSeriesEuler f) := by
  ext n
  simp only [coeff_nomeSeriesEuler, coeff_rescale]
  ring

private theorem nomeSeriesEval_euler_at {f g : PowerSeries ℝ} (h : CoefficientMajorant f g)
    {q q₀ : ℝ} (hq₀ : 0 < q₀) (hq : |q| < q₀)
    (hg : Summable (fun n : ℕ => coeff n g * q₀^n)) :
    nomeSeriesEval (nomeSeriesEuler f) q = parameterEuler (nomeSeriesEval f) q := by
  let F := rescale q₀ f
  have hg₀ (n : ℕ) : 0 ≤ coeff n g * q₀^n := mul_nonneg (h.nonneg n) (by positivity)
  have hF : PolynomialCoefficientBound F := by
    apply polynomialCoefficientBound_of_bounded (tsum_nonneg hg₀)
    intro n
    change ‖coeff n (rescale q₀ f)‖ ≤ _
    rw [coeff_rescale, norm_mul, Real.norm_of_nonneg (pow_nonneg hq₀.le n), Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (h n) (pow_nonneg hq₀.le n)).trans
      (by rw [mul_comm]; exact hg.le_tsum n (fun j _ => hg₀ j))
  have hx : ‖q/q₀‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hq₀, div_lt_iff₀ hq₀, one_mul]
    exact hq
  obtain ⟨C,hC,d,hcoeff⟩ := hF
  have hD : HasDerivAt (nomeSeriesEval F) (deriv (nomeSeriesEval F) (q/q₀)) (q/q₀) :=
    (scalarPowerSeries_hasDerivAt (fun n => coeff n F) C d hC hcoeff hx).differentiableAt.hasDerivAt
  have hd := hD.comp q ((hasDerivAt_id q).div_const q₀)
  change HasDerivAt (fun x : ℝ => nomeSeriesEval F (x/q₀)) _ q at hd
  have he : (fun x : ℝ => nomeSeriesEval F (x/q₀)) = nomeSeriesEval f :=
    funext (fun x => nomeSeriesEval_rescale_div f x hq₀.ne')
  rw [he] at hd
  unfold parameterEuler
  rw [hd.deriv]
  calc
    _ = nomeSeriesEval (nomeSeriesEuler F) (q/q₀) := by
      rw [show F = rescale q₀ f from rfl, nomeSeriesEuler_rescale, nomeSeriesEval_rescale_div _ _ hq₀.ne']
    _ = (q/q₀)*deriv (nomeSeriesEval F) (q/q₀) := nomeSeriesEval_euler ⟨C,hC,d,hcoeff⟩ hx
    _ = _ := by ring

private theorem succ_le_two_pow (n : ℕ) : (n : ℝ)+1 ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n hn =>
    rw [Nat.cast_succ, pow_succ]
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

private theorem euler_monomial_le {q q₀ : ℝ} (hq : 0 ≤ q) (hq₀ : 0 < q₀)
    (hle : q ≤ q₀/2) (n : ℕ) :
    ((n : ℝ)+1)*q^(n+1) ≤ (q/q₀)*q₀^(n+1) := by
  rw [pow_succ q, pow_succ q₀]
  calc
    _ ≤ (2:ℝ)^n * (q^n*q) := mul_le_mul_of_nonneg_right (succ_le_two_pow n) (by positivity)
    _ = (2*q)^n*q := by rw [mul_pow, mul_assoc]
    _ ≤ q₀^n*q := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) n) hq
    _ = _ := by field_simp [hq₀.ne']

private theorem nomeSeriesEuler_le_at {f g : PowerSeries ℝ} (h : CoefficientMajorant f g)
    {q q₀ : ℝ} (hq : 0 ≤ q) (hq₀ : 0 < q₀) (hle : q ≤ q₀/2)
    (hg : Summable (fun n : ℕ => coeff n g * q₀^n)) :
    |nomeSeriesEval (nomeSeriesEuler f) q| ≤ (q/q₀)*nomeSeriesTail g 1 q₀ := by
  let A (n : ℕ) := coeff (n+1) (nomeSeriesEuler f)*q^(n+1)
  let B (n : ℕ) := (q/q₀)*(coeff (n+1) g*q₀^(n+1))
  have hB : Summable B := ((summable_nat_add_iff 1).mpr hg).mul_left (q/q₀)
  have hbound (n : ℕ) : |A n| ≤ B n := by
    dsimp [A, B]
    rw [coeff_nomeSeriesEuler, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (pow_nonneg hq _), Nat.cast_succ, mul_comm ((n : ℝ)+1),
      mul_assoc, ← mul_left_comm (coeff (n+1) g)]
    exact mul_le_mul (h _) (euler_monomial_le hq hq₀ hle n) (by positivity) (h.nonneg _)
  have hA : Summable A := Summable.of_norm_bounded hB
    (fun n => by simpa only [Real.norm_eq_abs] using hbound n)
  have hA₀ : Summable (fun n : ℕ => coeff n (nomeSeriesEuler f)*q^n) :=
    (summable_nat_add_iff 1).mp hA
  have heqA : nomeSeriesEval (nomeSeriesEuler f) q = ∑' n, A n := by
    change (∑' n : ℕ, coeff n (nomeSeriesEuler f)*q^n) = _
    rw [hA₀.tsum_eq_zero_add]
    simp only [coeff_nomeSeriesEuler, Nat.cast_zero, zero_mul, zero_add, A]
  have heqB : (q/q₀)*nomeSeriesTail g 1 q₀ = ∑' n, B n := by
    unfold nomeSeriesTail B
    rw [tsum_mul_left]
  rw [heqA, heqB]
  exact abs_tsum_le_of_bound hB hbound

/-- Appendix B.5 uses a summable majorant at the stated radius, including the
endpoint for the cubic tail. The Euler term is the derivative of the sum. -/
theorem nomeSeries_radius_tail {f g : PowerSeries ℝ} (h : CoefficientMajorant f g)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (_hq₁ : q₀ < 1)
    (hg : Summable (fun n : ℕ => coeff n g * q₀^n)) :
    let ε := nomeSeriesEval g q₀ - coeff 0 g - coeff 1 g*q₀ - coeff 2 g*q₀^2
    (∀ q : ℝ, 0 < q → q ≤ q₀ → |nomeSeriesTail f 3 q| ≤ (q/q₀)^3 * ε) ∧
    ∀ q : ℝ, 0 < q → q ≤ q₀/2 →
      |nomeSeriesEval f q - coeff 0 f| ≤ (q/q₀)*(nomeSeriesEval g q₀ - coeff 0 g) ∧
      |parameterEuler (nomeSeriesEval f) q| ≤ (q/q₀)*(nomeSeriesEval g q₀ - coeff 0 g) := by
  have hsplit (k : ℕ) :
      (∑ n ∈ Finset.range k, coeff n g * q₀^n) + nomeSeriesTail g k q₀ = nomeSeriesEval g q₀ :=
    hg.sum_add_tsum_nat_add k
  have h₁ : nomeSeriesTail g 1 q₀ = nomeSeriesEval g q₀ - coeff 0 g := by
    simpa only [Finset.sum_range_one, pow_zero, mul_one, eq_sub_iff_add_eq, add_comm]
      using hsplit 1
  have h₃ : nomeSeriesTail g 3 q₀ =
      nomeSeriesEval g q₀ - coeff 0 g - coeff 1 g*q₀ - coeff 2 g*q₀^2 := by
    have hthree := hsplit 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, mul_one]
      at hthree
    linarith
  dsimp only
  rw [← h₃, ← h₁]
  refine ⟨fun q hq hle => nomeSeriesTail_le_at h hq.le hq₀ hle hg 3, ?_⟩
  intro q hq hle
  have hqle : q ≤ q₀ := by linarith
  have hs := nomeSeries_summable_at h hq.le hqle hg
  have hf₁ : nomeSeriesTail f 1 q = nomeSeriesEval f q - coeff 0 f := by
    have hsplit : (∑ n ∈ Finset.range 1, coeff n f * q^n) + nomeSeriesTail f 1 q =
        nomeSeriesEval f q := hs.sum_add_tsum_nat_add 1
    simpa only [Finset.sum_range_one, pow_zero, mul_one, eq_sub_iff_add_eq, add_comm] using hsplit
  constructor
  · rw [← hf₁, ← pow_one (q/q₀)]
    exact nomeSeriesTail_le_at h hq.le hq₀ hqle hg 1
  · have habs : |q| < q₀ := by rw [abs_of_pos hq]; linarith
    rw [← nomeSeriesEval_euler_at h hq₀ habs hg]
    exact nomeSeriesEuler_le_at h hq.le hq₀ hle hg

end

end PersymmetricExtremals.Chains.SineContinuum
