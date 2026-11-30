import PersymmetricExtremals.Chains.SineContinuum.NomeThetaSeries

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open PowerSeries Real Set Filter
open scoped Topology Classical

private def squareExponent (n : ℕ) : ℕ := (n + 1)^2

private theorem squareExponent_strictMono : StrictMono squareExponent := by
  intro a b hab
  unfold squareExponent
  nlinarith

private theorem squareAmplitude_summable {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Summable (fun n : ℕ => r ^ squareExponent n) :=
  (summable_geometric_of_lt_one hr.1.le hr.2).comp_injective squareExponent_strictMono.injective

private theorem squareAmplitude_antitone {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Antitone (fun n : ℕ => r ^ squareExponent n) :=
  fun _ _ h => pow_le_pow_of_le_one hr.1.le hr.2.le (squareExponent_strictMono.monotone h)

private theorem weightedSquare_summable {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Summable (fun n : ℕ => (squareExponent n : ℝ) * r ^ squareExponent n) := by
  have hn : ‖r‖ < 1 := by simpa only [Real.norm_of_nonneg hr.1.le] using hr.2
  have h : Summable (fun n : ℕ => (n : ℝ) * r^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  exact h.comp_injective squareExponent_strictMono.injective

private theorem weightedSquare_antitone {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hr₄ : r ≤ 1/4) : Antitone (fun n : ℕ => (squareExponent n : ℝ) * r ^ squareExponent n) := by
  apply antitone_nat_of_succ_le
  intro n
  have hr₀ : 0 < r := hr.1
  have hstep : squareExponent (n+1) = squareExponent n + (2*n+3) := by unfold squareExponent; ring
  have hweight : (squareExponent (n+1) : ℝ) ≤ 4 * (squareExponent n : ℝ) := by
    simp only [squareExponent, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hdelta : r ^ (2*n+3) ≤ 1/4 := by
    exact (pow_le_pow_of_le_one hr.1.le hr.2.le (show 1 ≤ 2*n+3 by omega)).trans
      (by simpa using hr₄)
  change (squareExponent (n+1) : ℝ) * r^squareExponent (n+1) ≤ _
  have hpow : r^squareExponent (n+1) = r^squareExponent n*r^(2*n+3) := by rw [hstep, pow_add]
  calc
    _ = ((squareExponent (n+1) : ℝ) * r^(2*n+3)) * r^squareExponent n := by
      rw [hpow]
      ring
    _ ≤ ((4 * (squareExponent n : ℝ)) * (1/4)) * r^squareExponent n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hweight hdelta (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

private theorem thetaFourNome_alternating {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    thetaFourNome r = 1 - 2 * ∑' n : ℕ, (-1 : ℝ) ^ n * r^squareExponent n := by
  rw [thetaFourNome_series hr, sigma₂]
  have h : (∑' n : ℕ, (-1 : ℝ)^(n+1)*r^((n+1)^2)) =
      -(∑' n : ℕ, (-1 : ℝ)^n*r^squareExponent n) := by
    rw [← tsum_neg]
    apply tsum_congr
    intro n
    rw [show (-1 : ℝ)^(n+1) = (-1)^n*(-1) from pow_succ _ _]
    unfold squareExponent
    ring
  rw [h]
  ring

/-- The first two alternating truncations of the fourth theta constant. -/
theorem thetaFourNome_alternating_bounds {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    1 - 2*r ≤ thetaFourNome r ∧ thetaFourNome r ≤ 1 - 2*r + 2*r^4 ∧
      thetaFourNome r ≤ 1 := by
  have hs := (squareAmplitude_summable hr).tendsto_alternating_series_tsum
  have ha := squareAmplitude_antitone hr
  have h0 := ha.alternating_series_le_tendsto hs 0
  have h2 := ha.alternating_series_le_tendsto hs 1
  have h1 := ha.tendsto_le_alternating_series hs 0
  simp only [Nat.mul_zero, Finset.range_zero, Finset.sum_empty] at h0
  norm_num [squareExponent, Finset.sum_range_succ] at h2 h1
  rw [thetaFourNome_alternating hr]
  simp only [squareExponent] at h0 ⊢
  constructor
  · linarith
  · exact ⟨by linarith, by linarith⟩

private theorem thetaFourNome_differentiableAt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ thetaFourNome r := by
  obtain ⟨a, ha, d, h⟩ := thetaFourSeries_bound
  have hnorm : ‖r‖ < 1 := by simpa only [Real.norm_of_nonneg hr.1.le] using hr.2
  have hd := (scalarPowerSeries_hasDerivAt (fun n => coeff n thetaFourSeries)
    a d ha h hnorm).differentiableAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  exact (thetaFourSeries_eval hx).symm

private theorem thetaFour_euler_coefficients :
    nomeSeriesEuler thetaFourSeries =
      C 2 * exponentPowerSeries squareExponent (fun n => (n : ℝ) * (-1 : ℝ) ^ n) := by
  ext n
  unfold squareExponent
  simp only [coeff_nomeSeriesEuler, thetaFourSeries, map_add, coeff_C_mul, coeff_C,
    coeff_exponentPowerSeries]
  by_cases h : n = 0
  · subst n
    simp
  · simp only [h, ite_false, zero_add]
    split <;> ring

theorem thetaFourNome_euler_alternating {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    -parameterEuler thetaFourNome r =
      2 * ∑' n : ℕ, (-1 : ℝ)^n * ((squareExponent n : ℝ) * r^squareExponent n) := by
  have hn : ‖r‖ < 1 := by simpa only [Real.norm_of_nonneg hr.1.le] using hr.2
  have he : nomeSeriesEval thetaFourSeries =ᶠ[𝓝 r] thetaFourNome :=
    (show ∀ᶠ x in 𝓝 r, x ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhds hr.1 hr.2).mono
      fun _ hx => thetaFourSeries_eval hx
  have heul := nomeSeriesEval_euler thetaFourSeries_bound hn
  rw [he.deriv_eq] at heul
  unfold parameterEuler
  rw [← heul, thetaFour_euler_coefficients]
  unfold nomeSeriesEval scalarPowerSeries
  simp only [coeff_C_mul, mul_assoc, tsum_mul_left]
  change -(2 * nomeSeriesEval
    (exponentPowerSeries squareExponent (fun n => (n : ℝ) * (-1 : ℝ)^n)) r) = _
  rw [exponentPowerSeries_eval squareExponent_strictMono.injective, ← mul_neg, ← tsum_neg]
  congr 1
  apply tsum_congr
  intro n
  unfold squareExponent
  have hpar : (-1 : ℝ) ^ ((n+1)^2) = (-1 : ℝ) ^ (n+1) :=
    neg_one_pow_congr (Nat.even_pow' (by decide : 2 ≠ 0))
  rw [hpar, show (-1 : ℝ)^(n+1) = (-1)^n*(-1) from pow_succ _ _]
  ring

/-- The alternating derivative series bounds its positive first partial correction. -/
theorem thetaFourNome_euler_bounds {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hr₄ : r ≤ 1/4) :
    0 < -parameterEuler thetaFourNome r ∧ -parameterEuler thetaFourNome r ≤ 2*r := by
  have hs := (weightedSquare_summable hr).tendsto_alternating_series_tsum
  have ha := weightedSquare_antitone hr hr₄
  have h2 := ha.alternating_series_le_tendsto hs 1
  have h1 := ha.tendsto_le_alternating_series hs 0
  norm_num [squareExponent, Finset.sum_range_succ] at h2 h1
  rw [thetaFourNome_euler_alternating hr]
  simp only [squareExponent, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  have h₃ := pow_le_pow_left₀ hr.1.le hr₄ 3
  have hpos : 0 < r - 4*r^4 := by
    nlinarith [mul_le_mul_of_nonneg_left h₃ hr.1.le, hr.1]
  exact ⟨by linarith, by linarith⟩

theorem nomePi_duplication {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    nomePi r = thetaFourNome (r^2)^2 := thetaNome_duplication hr

theorem nomePiOne_duplication {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    nomePiOne r = -16 * thetaFourNome (r^2) * parameterEuler thetaFourNome (r^2) := by
  have hr₂ : r^2 ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos hr.1 _, pow_lt_one₀ hr.1.le hr.2 (by decide)⟩
  have hEq : nomePi =ᶠ[𝓝 r] (fun x => thetaFourNome (x^2)^2) :=
    (show ∀ᶠ x in 𝓝 r, x ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhds hr.1 hr.2).mono
      fun _ hx => nomePi_duplication hx
  have hF : HasDerivAt thetaFourNome (deriv thetaFourNome (r^2)) (r^2) :=
    (thetaFourNome_differentiableAt hr₂).hasDerivAt
  have hG : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by simpa using hasDerivAt_pow 2 r
  have hC : HasDerivAt (fun x : ℝ => thetaFourNome (x^2)) (deriv thetaFourNome (r^2)*(2*r)) r :=
    hF.comp r (h := fun x : ℝ => x^2) hG
  have hD := (hC.pow 2).deriv
  change deriv (fun x : ℝ => thetaFourNome (x^2)^2) r = _ at hD
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hD
  unfold nomePiOne parameterEuler
  rw [hEq.deriv_eq, hD]
  ring

theorem thetaTwoNome_fourth_formula {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    thetaTwoNome r^4 = 16*r*sigma₁ r^4 := by
  have hnorm : ‖r‖ < 1 := by simpa only [Real.norm_of_nonneg hr.1.le] using hr.2
  rw [← thetaTwoFourthSeries_eval hr, thetaTwoFourthSeries,
    nomeSeriesEval_mul ((polynomialCoefficientBound_C 16).mul polynomialCoefficientBound_X)
      (sigmaSeries_bound.pow 4) hnorm,
    nomeSeriesEval_mul (polynomialCoefficientBound_C 16) polynomialCoefficientBound_X hnorm,
    nomeSeriesEval_C, nomeSeriesEval_X, nomeSeriesEval_pow sigmaSeries_bound hnorm, sigmaSeries_eval]

theorem thetaTwoNome_eighth_formula {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    thetaTwoNome r^8 = 256*r^2*sigma₁ r^8 := by
  rw [show (8 : ℕ) = 4*2 by decide, pow_mul (thetaTwoNome r), thetaTwoNome_fourth_formula hr]
  ring

theorem nomePi_lower_detail {r : ℝ} (hr : 0 < r) (hr0 : r^2 < 1/96) :
    (1 - 2*r^2)^2 ≤ nomePi r := by
  have hq : r ∈ Ioo (0 : ℝ) 1 := ⟨hr, by nlinarith⟩
  have hy : r^2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  rw [nomePi_duplication hq]
  exact pow_le_pow_left₀ (by linarith) (thetaFourNome_alternating_bounds hy).1 2

private theorem complement_inv_eighth {y : ℝ} (hy' : y < 1/96) :
    ((1-y)⁻¹)^8 < 9/8 := by
  have hcomp : (1-y)⁻¹ ≤ (1-(1/96 : ℝ))⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith)
  exact (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hcomp 8).trans_lt (by norm_num)

private theorem complement_pi_bounds {r : ℝ} (hr : 0 < r) (hr0 : r^2 < 1/96) :
    let y := r^2
    19/20 < (1-2*y)^2 ∧ (1-2*y)^2 ≤ nomePi r ∧ nomePi r ≤ 1 ∧
    0 < nomePiOne r ∧ nomePiOne r ≤ 32*y ∧
    0 < 64*y*((1-2*y)^4-4*y) ∧ 64*y*((1-2*y)^4-4*y) ≤ -nomePiTwo r ∧
    -nomePiTwo r ≤ 64*y*(1-y)⁻¹ ^ 8 ∧ 64*y*(1-y)⁻¹ ^ 8 < 72*y := by
  dsimp only
  let y := r^2
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hq : r ∈ Ioo (0 : ℝ) 1 := ⟨hr, by nlinarith⟩
  have hy4 : y ≤ 1/4 := by linarith
  have hyl : 0 ≤ 1 - 2*y := by linarith
  obtain ⟨hlo, _, hu⟩ := thetaFourNome_alternating_bounds hy
  obtain ⟨hd0, hdu⟩ := thetaFourNome_euler_bounds hy hy4
  have ht0 : 0 < thetaFourNome y := by linarith
  have hδ : nomePiOne r = 16 * thetaFourNome y * (-parameterEuler thetaFourNome y) := by
    rw [nomePiOne_duplication hq]
    ring
  have ha : 0 < nomePiOne r := by rw [hδ]; positivity
  have hb : nomePiOne r ≤ 32*y := by
    rw [hδ]
    have := mul_le_mul hu hdu hd0.le zero_le_one
    nlinarith
  have hp : (1-2*y)^2 ≤ nomePi r := nomePi_lower_detail hr hr0
  have hpu : nomePi r ≤ 1 := by
    rw [nomePi_duplication hq]
    exact (pow_le_pow_left₀ ht0.le hu 2).trans_eq (by norm_num)
  have hpl : (19/20 : ℝ) < (1-2*y)^2 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (47/48 : ℝ))
      (show (47/48 : ℝ) ≤ 1-2*y by linarith) 2
    exact (by norm_num : (19/20 : ℝ) < (47/48)^2).trans_le h
  have hdiff : 0 < (1-2*y)^4-4*y := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (47/48 : ℝ))
      (show (47/48 : ℝ) ≤ 1-2*y by linarith) 4
    linarith
  have hσₗ := sigma₁_lower hr.le hq.2
  have hσᵤ := sigma_nome_upper hr.le hq.2
  have hTₗ : 256*y ≤ thetaTwoNome r^8 := by
    rw [thetaTwoNome_eighth_formula hq]
    nlinarith [one_le_pow₀ hσₗ (n := 8)]
  have hTᵤ : thetaTwoNome r^8 ≤ 256*y*(1-y)⁻¹ ^ 8 := by
    rw [thetaTwoNome_eighth_formula hq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hσₗ) hσᵤ 8)
      (by positivity)
  have hP4 : (1-2*y)^4 ≤ nomePi r^2 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hp 2
  have hP0 : 0 ≤ nomePi r := (sq_nonneg _).trans hp
  have hP2 : nomePi r^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hP0 hpu 2
  have hl : (1-2*y)^4 * (256*y) ≤ nomePi r^2 * thetaTwoNome r^8 :=
    mul_le_mul hP4 hTₗ (by positivity) (by positivity)
  have hU : nomePi r^2 * thetaTwoNome r^8 ≤ 256*y*(1-y)⁻¹ ^ 8 := by
    simpa using mul_le_mul hP2 hTᵤ (by positivity) zero_le_one
  have hs : nomePiOne r^2 ≤ (32*y)^2 := pow_le_pow_left₀ ha.le hb 2
  have hI := complement_inv_eighth hr0
  refine ⟨hpl,hp,hpu,ha,hb,by positivity,?_,?_,?_⟩
  · unfold nomePiTwo
    nlinarith [hl, hs]
  · unfold nomePiTwo
    nlinarith [hU, sq_nonneg (nomePiOne r)]
  · have := mul_lt_mul_of_pos_left hI (show 0 < 64*y by positivity)
    linarith

/-- The alternating expansions, duplication, and the explicit bounds for the
first three factors of the complementary nome. -/
theorem nome_complement_core {r : ℝ} (hr : 0 < r) (hr0 : r^2 < 1/96) :
    let y := r^2
    nomePi r = thetaFourNome y^2 ∧
    nomePiOne r = -16 * thetaFourNome y * parameterEuler thetaFourNome y ∧
    thetaTwoNome r^8 = 256*y*sigma₁ r^8 ∧
    1 ≤ sigma₁ r ∧ sigma₁ r ≤ (1-y)⁻¹ ∧
    thetaFourNome y = 1 - 2 * (∑' n : ℕ, (-1 : ℝ)^n*y^((n+1)^2)) ∧
    -parameterEuler thetaFourNome y =
      2 * (∑' n : ℕ, (-1 : ℝ)^n*(((n+1)^2 : ℕ)*y^((n+1)^2))) ∧
    Antitone (fun n : ℕ => y^((n+1)^2)) ∧
    Antitone (fun n : ℕ => ((n+1)^2 : ℕ) * y^((n+1)^2)) ∧
    1 - 2*y ≤ thetaFourNome y ∧ thetaFourNome y ≤ 1 ∧
    0 < -parameterEuler thetaFourNome y ∧ -parameterEuler thetaFourNome y ≤ 2*y ∧
    (1-y)⁻¹ ^ 8 < 9/8 ∧ 19/20 < (1-2*y)^2 ∧ (1-2*y)^2 ≤ nomePi r ∧ nomePi r ≤ 1 ∧
    0 < nomePiOne r ∧ nomePiOne r ≤ 32*y ∧
    0 < 64*y*((1-2*y)^4-4*y) ∧ 64*y*((1-2*y)^4-4*y) ≤ -nomePiTwo r ∧
    -nomePiTwo r ≤ 64*y*(1-y)⁻¹ ^ 8 ∧ 64*y*(1-y)⁻¹ ^ 8 < 72*y := by
  have hq : r ∈ Ioo (0 : ℝ) 1 := ⟨hr, by nlinarith⟩
  have hy : r^2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hD := thetaFourNome_euler_bounds hy (by linarith)
  obtain ⟨hlo, _, hup⟩ := thetaFourNome_alternating_bounds hy
  refine ⟨nomePi_duplication hq, nomePiOne_duplication hq, thetaTwoNome_eighth_formula hq,
    sigma₁_lower hr.le hq.2, sigma_nome_upper hr.le hq.2, thetaFourNome_alternating hy,
    thetaFourNome_euler_alternating hy, squareAmplitude_antitone hy,
    weightedSquare_antitone hy (by linarith), hlo, hup, hD.1, hD.2, complement_inv_eighth hr0,
    complement_pi_bounds hr hr0⟩

theorem thetaFourSeries_rescale : thetaFourSeries = PowerSeries.rescale (-1) thetaThreeSeries := by
  ext n
  simp only [thetaFourSeries, thetaThreeSeries, coeff_rescale, map_add, coeff_C_mul, coeff_C,
    coeff_exponentPowerSeries]
  by_cases h : n = 0
  · subst n
    simp
  · simp only [h, ite_false, zero_add]
    split <;> ring

private theorem nomeSeriesEval_neg_thetaThree (r : ℝ) :
    nomeSeriesEval thetaThreeSeries (-r) = nomeSeriesEval thetaFourSeries r := by
  rw [thetaFourSeries_rescale]
  unfold nomeSeriesEval scalarPowerSeries
  apply tsum_congr
  intro n
  change coeff n thetaThreeSeries * (-r)^n =
    coeff n (PowerSeries.rescale (-1) thetaThreeSeries) * r^n
  rw [coeff_rescale, show -r = (-1)*r by ring, mul_pow]
  ring

private theorem thetaThreeSeries_coeff_nonneg (n : ℕ) : 0 ≤ coeff n thetaThreeSeries := by
  simp only [thetaThreeSeries, map_add, coeff_C_mul, coeff_C, coeff_exponentPowerSeries]
  split <;> split <;> norm_num

private theorem series_pow_coeff_nonneg {f : PowerSeries ℝ} (h : ∀ n, 0 ≤ coeff n f)
    (k n : ℕ) : 0 ≤ coeff n (f^k) := by
  induction k generalizing n with
  | zero => rw [pow_zero, coeff_one]; split <;> norm_num
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (ih _) (h _))

theorem thetaComplement_coeff_nonneg (n : ℕ) :
    0 ≤ coeff n (thetaThreeSeries^4 + thetaFourSeries^4) := by
  rw [thetaFourSeries_rescale, ← map_pow, map_add, coeff_rescale]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, one_mul]
    exact add_nonneg (series_pow_coeff_nonneg thetaThreeSeries_coeff_nonneg 4 n)
      (series_pow_coeff_nonneg thetaThreeSeries_coeff_nonneg 4 n)
  · rw [h.neg_one_pow, neg_one_mul, add_neg_cancel]

private theorem thetaComplement_series_eval {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval (thetaThreeSeries^4 + thetaFourSeries^4) r =
      thetaThreeNome r^4 + thetaFourNome r^4 := by
  have hnorm : ‖r‖ < 1 := by simpa only [Real.norm_of_nonneg hr.1.le] using hr.2
  rw [nomeSeriesEval_add (thetaThreeSeries_bound.pow 4) (thetaFourSeries_bound.pow 4) hnorm,
    nomeSeriesEval_pow thetaThreeSeries_bound hnorm, nomeSeriesEval_pow thetaFourSeries_bound hnorm,
    thetaThreeSeries_eval hr, thetaFourSeries_eval hr]

theorem thetaComplement_series_value {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    thetaThreeNome r^4 + thetaFourNome r^4 =
      nomeSeriesEval thetaThreeSeries r^4 + nomeSeriesEval thetaThreeSeries (-r)^4 :=
  by rw [thetaThreeSeries_eval hr, nomeSeriesEval_neg_thetaThree, thetaFourSeries_eval hr]

theorem thetaComplement_value_majorant {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 51/500) :
    thetaThreeNome r^4 + thetaFourNome r^4 ≤
      2*(1-2*(51/500 : ℝ)+2*(51/500 : ℝ)^4)^4 +
        16*(51/500 : ℝ)*(1-(51/500 : ℝ)^2)⁻¹ ^ 4 ∧
    2*(1-2*(51/500 : ℝ)+2*(51/500 : ℝ)^4)^4 +
        16*(51/500 : ℝ)*(1-(51/500 : ℝ)^2)⁻¹ ^ 4 < 13/5 := by
  let R : ℝ := 51/500
  have hq : r ∈ Ioo (0 : ℝ) 1 := ⟨hr, hr₁.trans_lt (by norm_num)⟩
  have hR : R ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num [R]
  have hnormr : ‖r‖ < 1 := by simpa only [Real.norm_of_nonneg hr.le] using hq.2
  have hnormR : ‖R‖ < 1 := by simpa only [Real.norm_of_nonneg hR.1.le] using hR.2
  have hbound := (thetaThreeSeries_bound.pow 4).add (thetaFourSeries_bound.pow 4)
  have hmono :=
    (nomeSeries_summable hbound hnormr).tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr₁ n)
        (thetaComplement_coeff_nonneg n)) (nomeSeries_summable hbound hnormR)
  change nomeSeriesEval _ r ≤ nomeSeriesEval _ R at hmono
  rw [thetaComplement_series_eval hq, thetaComplement_series_eval hR] at hmono
  have h4up := (thetaFourNome_alternating_bounds hR).2.1
  have h4pos := (thetaFourNome_alternating_bounds hR).1
  have hfour : thetaFourNome R^4 ≤ (1-2*R+2*R^4)^4 :=
    pow_le_pow_left₀ (by linarith [show 0 ≤ 1-2*R by norm_num [R]]) h4up 4
  have htwo := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((zero_le_one : (0:ℝ) ≤ 1).trans (sigma₁_lower hR.1.le hR.2))
      (sigma_nome_upper hR.1.le hR.2) 4) (show 0 ≤ 16*R by positivity)
  rw [thetaThreeNome_quartic hR, thetaTwoNome_fourth_formula hR] at hmono
  refine ⟨?_, by norm_num⟩
  change _ ≤ 2*(1-2*R+2*R^4)^4 + 16*R*(1-R^2)⁻¹ ^ 4
  exact hmono.trans ((add_le_add (add_le_add htwo hfour) hfour).trans_eq (by ring))

/-- The remaining theta multiplier in (6.12), with both printed constants. -/
theorem thetaComplement_product_majorant {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 51/500) (hy : r^2 < 1/96) :
    (thetaThreeNome r^4 + thetaFourNome r^4) * thetaTwoNome r^8 ≤
      (13/5)*(256 : ℝ)*(9/8)*r^2 ∧
    (13/5)*(256 : ℝ)*(9/8)*r^2 < 750*r^2 := by
  have hq : r ∈ Ioo (0 : ℝ) 1 := ⟨hr, hr₁.trans_lt (by norm_num)⟩
  obtain ⟨h₁, h₂⟩ := thetaComplement_value_majorant hr hr₁
  have hs := (pow_le_pow_left₀ ((zero_le_one : (0:ℝ) ≤ 1).trans (sigma₁_lower hr.le hq.2))
    (sigma_nome_upper hr.le hq.2) 8).trans (complement_inv_eighth hy).le
  constructor
  · rw [thetaTwoNome_eighth_formula hq]
    calc
      _ ≤ (13/5) * (256*r^2*sigma₁ r^8) :=
        mul_le_mul_of_nonneg_right (h₁.trans h₂.le) (by positivity)
      _ ≤ (13/5) * (256*r^2*(9/8)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (by norm_num)
      _ = _ := by ring
  · nlinarith [show 0 < r^2 by positivity]

/-- The four complementary-nome inequalities from (6.12). -/
theorem nome_complement_bounds {r : ℝ} (hr : 0 < r) (hr0 : r < 51/500)
    (hy : r^2 < 1/96) :
    19/20 ≤ nomePi r ∧ nomePi r ≤ 1 ∧
    0 < nomePiOne r ∧ nomePiOne r ≤ 32*r^2 ∧
    0 < -nomePiTwo r ∧ -nomePiTwo r ≤ 72*r^2 ∧
    (thetaThreeNome r^4 + thetaFourNome r^4) * thetaTwoNome r^8 ≤ 750*r^2 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := complement_pi_bounds hr hy
  obtain ⟨h₁₀,h₁₁⟩ := thetaComplement_product_majorant hr hr0.le hy
  exact ⟨h₁.le.trans h₂,h₃,h₄,h₅,h₆.trans_le h₇,h₈.trans h₉.le,h₁₀.trans h₁₁.le⟩

end
end PersymmetricExtremals.Chains.SineContinuum
