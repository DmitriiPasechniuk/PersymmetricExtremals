import PersymmetricExtremals.Chains.SineContinuum.NomeMajorants

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open PowerSeries Real Set Filter
open scoped Topology Classical

theorem CoefficientMajorant.eval_le {f g : PowerSeries ℝ} (h : CoefficientMajorant f g)
    (hf : PolynomialCoefficientBound f) (hg : PolynomialCoefficientBound g) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) : nomeSeriesEval f q ≤ nomeSeriesEval g q :=
  nomeSeriesEval_mono hf hg hq hq1 (fun n => (le_abs_self _).trans (h n))

theorem nomeSeriesEval_nonneg {f : PowerSeries ℝ} (hf : ∀ n, 0 ≤ coeff n f)
    {q : ℝ} (hq : 0 ≤ q) : 0 ≤ nomeSeriesEval f q :=
  tsum_nonneg (fun n => mul_nonneg (hf n) (pow_nonneg hq _))

def geometricNomeSeries : PowerSeries ℝ := mk (fun _ => 1)

def geometricEvenNomeSeries : PowerSeries ℝ := exponentPowerSeries (fun n => 2*n) (fun _ => 1)

def thetaThreeGeometricSeries : PowerSeries ℝ := C 1 + C 2 * (X * geometricNomeSeries)

@[simp] theorem geometricNomeSeries_coeff (n : ℕ) : coeff n geometricNomeSeries = 1 := by
  simp [geometricNomeSeries]

@[simp] theorem geometricEvenNomeSeries_coeff (n : ℕ) :
    coeff n geometricEvenNomeSeries = if n % 2 = 0 then 1 else 0 := by
  have h : n ∈ Set.range (fun k : ℕ => 2*k) ↔ n % 2 = 0 := by
    constructor
    · rintro ⟨k, rfl⟩
      change (2*k)%2 = 0
      omega
    · intro hn
      refine ⟨n/2, ?_⟩
      change 2*(n/2) = n
      omega
  rw [geometricEvenNomeSeries, coeff_exponentPowerSeries, h]
  by_cases hp : n % 2 = 0 <;> simp [hp]

theorem geometricNomeSeries_bound : PolynomialCoefficientBound geometricNomeSeries :=
  polynomialCoefficientBound_of_bounded zero_le_one (by simp)

theorem geometricEvenNomeSeries_bound : PolynomialCoefficientBound geometricEvenNomeSeries :=
  exponentPowerSeries_bound _ _ zero_le_one (by simp)

theorem thetaThreeGeometricSeries_bound : PolynomialCoefficientBound thetaThreeGeometricSeries :=
  (polynomialCoefficientBound_C 1).add
    ((polynomialCoefficientBound_C 2).mul (polynomialCoefficientBound_X.mul geometricNomeSeries_bound))

theorem geometricNomeSeries_eval {q : ℝ} (hq : ‖q‖ < 1) :
    nomeSeriesEval geometricNomeSeries q = (1-q)⁻¹ := by
  simp only [nomeSeriesEval, scalarPowerSeries, geometricNomeSeries_coeff, one_mul]
  exact tsum_geometric_of_norm_lt_one hq

theorem geometricEvenNomeSeries_eval {q : ℝ} (hq : ‖q‖ < 1) :
    nomeSeriesEval geometricEvenNomeSeries q = (1-q^2)⁻¹ := by
  have hh : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  rw [geometricEvenNomeSeries, exponentPowerSeries_eval
    (show Function.Injective (fun n : ℕ => 2*n) from by
      intro a b h
      change 2*a = 2*b at h
      omega)]
  simp only [one_mul, pow_mul]
  exact tsum_geometric_of_norm_lt_one hh

theorem thetaThreeGeometricSeries_eval {q : ℝ} (hq : ‖q‖ < 1) :
    nomeSeriesEval thetaThreeGeometricSeries q = (1+q)/(1-q) := by
  have hq1 : q < 1 := (le_abs_self q).trans_lt (by simpa only [Real.norm_eq_abs] using hq)
  rw [thetaThreeGeometricSeries,
    nomeSeriesEval_add (polynomialCoefficientBound_C 1)
      ((polynomialCoefficientBound_C 2).mul (polynomialCoefficientBound_X.mul geometricNomeSeries_bound)) hq,
    nomeSeriesEval_mul (polynomialCoefficientBound_C 2)
      (polynomialCoefficientBound_X.mul geometricNomeSeries_bound) hq,
    nomeSeriesEval_mul polynomialCoefficientBound_X geometricNomeSeries_bound hq,
    nomeSeriesEval_C, nomeSeriesEval_C, nomeSeriesEval_X, geometricNomeSeries_eval hq]
  field_simp [(sub_pos.mpr hq1).ne']
  ring

private theorem geometricNomeSeries_inverse :
    geometricNomeSeries * (1-X) = 1 := by
  ext n
  cases n with
  | zero => simp [mul_sub, map_sub, coeff_mul]
  | succ n => simp [mul_sub, map_sub, coeff_succ_mul_X, coeff_one]

private theorem geometricEvenNomeSeries_inverse :
    geometricEvenNomeSeries * (1-X^2) = 1 := by
  ext n
  cases n with
  | zero => norm_num [mul_sub, map_sub, coeff_mul, coeff_X_pow]
  | succ n =>
    cases n with
    | zero =>
      simp [mul_sub, map_sub, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_X_pow, coeff_one]
    | succ n =>
      change coeff (n+2) (geometricEvenNomeSeries*(1-X^2)) = coeff (n+2) (1 : PowerSeries ℝ)
      rw [mul_sub, map_sub, mul_one, coeff_mul_X_pow, geometricEvenNomeSeries_coeff,
        geometricEvenNomeSeries_coeff, coeff_one]
      simp only [show (n+2)%2 = n%2 by omega, show n+2 ≠ 0 by omega, ite_false, sub_self]

private theorem thetaThreeGeometricSeries_product :
    geometricEvenNomeSeries * thetaThreeGeometricSeries = geometricNomeSeries^2 := by
  have hθ : thetaThreeGeometricSeries = geometricNomeSeries * (1+X) := by
    unfold thetaThreeGeometricSeries
    simp only [map_one, map_ofNat]
    linear_combination -geometricNomeSeries_inverse
  have hE : geometricEvenNomeSeries * (1+X) = geometricNomeSeries := by
    calc
      _ = (geometricEvenNomeSeries * (1+X)) * (geometricNomeSeries * (1-X)) := by
        rw [geometricNomeSeries_inverse, mul_one]
      _ = (geometricEvenNomeSeries * (1-X^2)) * geometricNomeSeries := by ring
      _ = _ := by rw [geometricEvenNomeSeries_inverse, one_mul]
  rw [hθ]
  calc
    _ = (geometricEvenNomeSeries * (1+X)) * geometricNomeSeries := by ring
    _ = _ := by rw [hE, pow_two]

theorem sigmaSeries_geometric_majorant : CoefficientMajorant sigmaSeries geometricEvenNomeSeries := by
  intro n
  rw [abs_of_nonneg (sigmaSeries_nonneg n), geometricEvenNomeSeries_coeff, sigmaSeries,
    coeff_exponentPowerSeries]
  split
  · rename_i hn
    obtain ⟨k, rfl⟩ := hn
    have h : k*(k+1)%2 = 0 := by
      rw [Nat.mul_mod, Nat.add_mod]
      have hk : k%2 = 0 ∨ k%2 = 1 := by omega
      rcases hk with hk|hk <;> simp [hk]
    rw [h, ite_eq_left rfl]
  · split <;> norm_num

theorem thetaThreeSeries_geometric_majorant : CoefficientMajorant thetaThreeSeries thetaThreeGeometricSeries := by
  intro n
  rw [abs_of_nonneg (thetaThreeSeries_nonneg n)]
  unfold thetaThreeSeries thetaThreeGeometricSeries
  simp only [map_add, coeff_C_mul, coeff_exponentPowerSeries]
  apply add_le_add_right
  cases n with
  | zero =>
    rw [coeff_zero_X_mul]
    have h : (0 : ℕ) ∉ Set.range (fun n : ℕ => (n+1)^2) := by
      rintro ⟨k, hk⟩
      change (k+1)^2 = 0 at hk
      have hn : 0 < (k+1)^2 := by positivity
      omega
    simp only [ite_eq_right h, mul_zero, le_refl]
  | succ n =>
    rw [coeff_succ_X_mul, geometricNomeSeries_coeff]
    split <;> norm_num

theorem tauSeries_geometric_majorant :
    CoefficientMajorant tauSeries (geometricNomeSeries^4) := by
  have h := (sigmaSeries_geometric_majorant.pow 2).mul (thetaThreeSeries_geometric_majorant.pow 2)
  have he : geometricEvenNomeSeries^2 * thetaThreeGeometricSeries^2 = geometricNomeSeries^4 := by
    rw [← mul_pow, thetaThreeGeometricSeries_product, ← pow_mul]
  rw [he] at h
  exact h

def chiGeometricSeries : PowerSeries ℝ :=
  geometricNomeSeries^4 + C 2 * nomeSeriesEuler (geometricNomeSeries^4)

theorem chiSeries_geometric_majorant : CoefficientMajorant chiSeries chiGeometricSeries :=
  tauSeries_geometric_majorant.add ((CoefficientMajorant.C (by norm_num)).mul
    tauSeries_geometric_majorant.euler)

theorem tau_nome_geometric {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeTau q ≤ (1-q)⁻¹^4 := by
  have hh : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have h := tauSeries_geometric_majorant.eval_le tauSeries_bound
    (geometricNomeSeries_bound.pow 4) hq.1.le hq.2
  rwa [tauSeries_eval hq, nomeSeriesEval_pow geometricNomeSeries_bound hh, geometricNomeSeries_eval hh] at h

theorem chiGeometricSeries_eval {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval chiGeometricSeries q = (1+7*q) / (1-q)^5 := by
  have hnorm : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have hb := geometricNomeSeries_bound.pow 4
  have hE : nomeSeriesEval (geometricNomeSeries^4) =ᶠ[𝓝 q] (fun t => (1-t)⁻¹^4) :=
    (show ∀ᶠ t in 𝓝 q, t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhds hq.1 hq.2).mono fun t ht => by
      have ht' : ‖t‖ < 1 := by simpa only [Real.norm_of_nonneg ht.1.le] using ht.2
      rw [nomeSeriesEval_pow geometricNomeSeries_bound ht', geometricNomeSeries_eval ht']
  have hne := (sub_pos.mpr hq.2).ne'
  have hD := ((((hasDerivAt_id q).const_sub 1).inv hne).pow 4).deriv
  have hD' : deriv (fun t : ℝ => (1-t)⁻¹^4) q = 4/(1-q)^5 := by
    change deriv (fun t : ℝ => (1-t)⁻¹^4) q = _ at hD
    rw [hD]
    norm_num
    field_simp [hne]
  rw [chiGeometricSeries, nomeSeriesEval_add hb ((polynomialCoefficientBound_C 2).mul hb.euler) hnorm,
    nomeSeriesEval_mul (polynomialCoefficientBound_C 2) hb.euler hnorm, nomeSeriesEval_C,
    nomeSeriesEval_euler hb hnorm, hE.deriv_eq, hD', hE.eq_of_nhds]
  field_simp [hne]
  ring

theorem chi_nome_geometric {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeChi q ≤ (1+7*q)/(1-q)^5 := by
  have hb := geometricNomeSeries_bound.pow 4
  have h := chiSeries_geometric_majorant.eval_le chiSeries_bound
    (hb.add ((polynomialCoefficientBound_C 2).mul hb.euler)) hq.1.le hq.2
  rwa [chiSeries_eval hq, chiGeometricSeries_eval hq] at h

theorem thetaThree_nome_geometric {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    thetaThreeNome q ≤ (1+q)/(1-q) := by
  have hh : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have h := thetaThreeSeries_geometric_majorant.eval_le thetaThreeSeries_bound
    thetaThreeGeometricSeries_bound hq.1.le hq.2
  rwa [thetaThreeSeries_eval hq, thetaThreeGeometricSeries_eval hh] at h

theorem nomeTau_pos_of_mem {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) : 0 < nomeTau q := by
  have hv : 0 < -log q/π := div_pos (neg_pos.mpr (log_neg hq.1 hq.2)) pi_pos
  exact mul_pos (sq_pos_of_pos ((by norm_num : (0:ℝ)<1).trans_le (sigma₁_lower hq.1.le hq.2)))
    (sq_pos_of_pos (gaussianTheta_positive 0 hv))

theorem nomeTau_euler_nonneg {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    0 ≤ parameterEuler nomeTau q := by
  have hh : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have he : nomeSeriesEval tauSeries =ᶠ[𝓝 q] nomeTau :=
    (show ∀ᶠ t in 𝓝 q, t ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhds hq.1 hq.2).mono fun _ ht =>
      tauSeries_eval ht
  have h := nomeSeriesEval_nonneg
    (fun n => by rw [coeff_nomeSeriesEuler]; exact mul_nonneg (by positivity) (tauSeries_nonneg n)) hq.1.le
  rwa [nomeSeriesEval_euler tauSeries_bound hh, he.deriv_eq] at h

end
end PersymmetricExtremals.Chains.SineContinuum
