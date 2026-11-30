import PersymmetricExtremals.Chains.SineContinuum.NomeGeometricBounds

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open PowerSeries Set Filter Real
open scoped Topology

def kernelCFirstSeries (theta : PowerSeries ℝ) : PowerSeries ℝ :=
  tauSeries^3 * (thetaThreeSeries^4 + thetaTwoFourthSeries) * theta^8

def kernelCSecondSeries (sign : ℝ) (theta : PowerSeries ℝ) : PowerSeries ℝ :=
  C 3 * chiSeries * (chiSeries^2 + C sign * (tauSeries^2 * theta^8))

def kernelCThirdSeries (sign : ℝ) : PowerSeries ℝ :=
  C (sign*256) * X * tauSeries^4 * chiSeries

def kernelEFirstSeries (sign : ℝ) (theta : PowerSeries ℝ) : PowerSeries ℝ :=
  C 6 * tauSeries * (C 3 * chiSeries^2 + C sign * (tauSeries^2 * theta^8))

def kernelESecondSeries (sign : ℝ) : PowerSeries ℝ :=
  C (sign*512) * X * tauSeries^5

def kernelCSeries : PowerSeries ℝ :=
  kernelCFirstSeries thetaFourSeries + kernelCSecondSeries (-1) thetaFourSeries + kernelCThirdSeries (-1)

def kernelCMajorantSeries : PowerSeries ℝ :=
  kernelCFirstSeries thetaThreeSeries + kernelCSecondSeries 1 thetaThreeSeries + kernelCThirdSeries 1

def kernelESeries : PowerSeries ℝ := kernelEFirstSeries (-1) thetaFourSeries + kernelESecondSeries (-1)

def kernelEMajorantSeries : PowerSeries ℝ :=
  kernelEFirstSeries 1 thetaThreeSeries + kernelESecondSeries 1

def kernelPSeries : PowerSeries ℝ := tauSeries^2 * chiSeries

theorem kernelCFirstSeries_bound {theta : PowerSeries ℝ} (ht : PolynomialCoefficientBound theta) :
    PolynomialCoefficientBound (kernelCFirstSeries theta) :=
  ((tauSeries_bound.pow 3).mul ((thetaThreeSeries_bound.pow 4).add thetaTwoFourthSeries_bound)).mul
    (ht.pow 8)

theorem kernelCSecondSeries_bound {theta : PowerSeries ℝ} (ht : PolynomialCoefficientBound theta)
    (sign : ℝ) : PolynomialCoefficientBound (kernelCSecondSeries sign theta) :=
  ((polynomialCoefficientBound_C 3).mul chiSeries_bound).mul
    ((chiSeries_bound.pow 2).add ((polynomialCoefficientBound_C sign).mul
      ((tauSeries_bound.pow 2).mul (ht.pow 8))))

theorem kernelCThirdSeries_bound (sign : ℝ) :
    PolynomialCoefficientBound (kernelCThirdSeries sign) :=
  (((polynomialCoefficientBound_C (sign*256)).mul polynomialCoefficientBound_X).mul
    (tauSeries_bound.pow 4)).mul chiSeries_bound

theorem kernelEFirstSeries_bound {theta : PowerSeries ℝ} (ht : PolynomialCoefficientBound theta)
    (sign : ℝ) : PolynomialCoefficientBound (kernelEFirstSeries sign theta) :=
  ((polynomialCoefficientBound_C 6).mul tauSeries_bound).mul
    (((polynomialCoefficientBound_C 3).mul (chiSeries_bound.pow 2)).add
      ((polynomialCoefficientBound_C sign).mul ((tauSeries_bound.pow 2).mul (ht.pow 8))))

theorem kernelESecondSeries_bound (sign : ℝ) :
    PolynomialCoefficientBound (kernelESecondSeries sign) :=
  ((polynomialCoefficientBound_C (sign*512)).mul polynomialCoefficientBound_X).mul
    (tauSeries_bound.pow 5)

theorem kernelCSeries_bound : PolynomialCoefficientBound kernelCSeries :=
  ((kernelCFirstSeries_bound thetaFourSeries_bound).add (kernelCSecondSeries_bound thetaFourSeries_bound _)).add
    (kernelCThirdSeries_bound _)

theorem kernelCMajorantSeries_bound : PolynomialCoefficientBound kernelCMajorantSeries :=
  ((kernelCFirstSeries_bound thetaThreeSeries_bound).add (kernelCSecondSeries_bound thetaThreeSeries_bound _)).add
    (kernelCThirdSeries_bound _)

theorem kernelESeries_bound : PolynomialCoefficientBound kernelESeries :=
  (kernelEFirstSeries_bound thetaFourSeries_bound _).add (kernelESecondSeries_bound _)

theorem kernelEMajorantSeries_bound : PolynomialCoefficientBound kernelEMajorantSeries :=
  (kernelEFirstSeries_bound thetaThreeSeries_bound _).add (kernelESecondSeries_bound _)

theorem kernelPSeries_bound : PolynomialCoefficientBound kernelPSeries := (tauSeries_bound.pow 2).mul chiSeries_bound

private theorem nomeKernelCFirstSeries_eval {theta : PowerSeries ℝ} (ht : PolynomialCoefficientBound theta)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval (kernelCFirstSeries theta) q =
      nomeTau q^3 * (thetaThreeNome q^4 + thetaTwoNome q^4) * (nomeSeriesEval theta q)^8 := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have hA := tauSeries_bound.pow 3
  have hB := (thetaThreeSeries_bound.pow 4).add thetaTwoFourthSeries_bound
  rw [kernelCFirstSeries, nomeSeriesEval_mul (hA.mul hB) (ht.pow 8) h,
    nomeSeriesEval_mul hA hB h,
    nomeSeriesEval_add (thetaThreeSeries_bound.pow 4) thetaTwoFourthSeries_bound h,
    nomeSeriesEval_pow tauSeries_bound h, nomeSeriesEval_pow thetaThreeSeries_bound h,
    nomeSeriesEval_pow ht h, tauSeries_eval hq, thetaThreeSeries_eval hq, thetaTwoFourthSeries_eval hq]

private theorem nomeKernelCSecondSeries_eval {theta : PowerSeries ℝ} (ht : PolynomialCoefficientBound theta)
    (sign : ℝ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval (kernelCSecondSeries sign theta) q =
      3 * nomeChi q * (nomeChi q^2 + sign * (nomeTau q^2 * (nomeSeriesEval theta q)^8)) := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have hA := (polynomialCoefficientBound_C 3).mul chiSeries_bound
  have hB := (tauSeries_bound.pow 2).mul (ht.pow 8)
  have hC := (polynomialCoefficientBound_C sign).mul hB
  rw [kernelCSecondSeries, nomeSeriesEval_mul hA ((chiSeries_bound.pow 2).add hC) h,
    nomeSeriesEval_mul (polynomialCoefficientBound_C 3) chiSeries_bound h,
    nomeSeriesEval_add (chiSeries_bound.pow 2) hC h,
    nomeSeriesEval_mul (polynomialCoefficientBound_C sign) hB h,
    nomeSeriesEval_mul (tauSeries_bound.pow 2) (ht.pow 8) h,
    nomeSeriesEval_pow tauSeries_bound h, nomeSeriesEval_pow chiSeries_bound h,
    nomeSeriesEval_pow ht h, nomeSeriesEval_C, nomeSeriesEval_C,
    chiSeries_eval hq, tauSeries_eval hq]

private theorem nomeKernelCThirdSeries_eval (sign : ℝ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval (kernelCThirdSeries sign) q = sign*256*q*nomeTau q^4*nomeChi q := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have hA := (polynomialCoefficientBound_C (sign*256)).mul polynomialCoefficientBound_X
  rw [kernelCThirdSeries, nomeSeriesEval_mul (hA.mul (tauSeries_bound.pow 4)) chiSeries_bound h,
    nomeSeriesEval_mul hA (tauSeries_bound.pow 4) h,
    nomeSeriesEval_mul (polynomialCoefficientBound_C (sign*256)) polynomialCoefficientBound_X h,
    nomeSeriesEval_C, nomeSeriesEval_X, nomeSeriesEval_pow tauSeries_bound h,
    tauSeries_eval hq, chiSeries_eval hq]

private theorem nomeKernelEFirstSeries_eval {theta : PowerSeries ℝ} (ht : PolynomialCoefficientBound theta)
    (sign : ℝ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval (kernelEFirstSeries sign theta) q =
      6 * nomeTau q * (3 * nomeChi q^2 + sign * (nomeTau q^2 * (nomeSeriesEval theta q)^8)) := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have hA := (polynomialCoefficientBound_C 6).mul tauSeries_bound
  have hB := (polynomialCoefficientBound_C 3).mul (chiSeries_bound.pow 2)
  have hC := (tauSeries_bound.pow 2).mul (ht.pow 8)
  have hD := (polynomialCoefficientBound_C sign).mul hC
  rw [kernelEFirstSeries, nomeSeriesEval_mul hA (hB.add hD) h,
    nomeSeriesEval_mul (polynomialCoefficientBound_C 6) tauSeries_bound h,
    nomeSeriesEval_add hB hD h,
    nomeSeriesEval_mul (polynomialCoefficientBound_C 3) (chiSeries_bound.pow 2) h,
    nomeSeriesEval_mul (polynomialCoefficientBound_C sign) hC h,
    nomeSeriesEval_mul (tauSeries_bound.pow 2) (ht.pow 8) h,
    nomeSeriesEval_pow tauSeries_bound h, nomeSeriesEval_pow chiSeries_bound h,
    nomeSeriesEval_pow ht h, nomeSeriesEval_C, nomeSeriesEval_C, nomeSeriesEval_C,
    chiSeries_eval hq, tauSeries_eval hq]

private theorem nomeKernelESecondSeries_eval (sign : ℝ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval (kernelESecondSeries sign) q = sign*512*q*nomeTau q^5 := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have hA := (polynomialCoefficientBound_C (sign*512)).mul polynomialCoefficientBound_X
  rw [kernelESecondSeries, nomeSeriesEval_mul hA (tauSeries_bound.pow 5) h,
    nomeSeriesEval_mul (polynomialCoefficientBound_C (sign*512)) polynomialCoefficientBound_X h,
    nomeSeriesEval_C, nomeSeriesEval_X, nomeSeriesEval_pow tauSeries_bound h, tauSeries_eval hq]

theorem nomeKernelCSeries_eval {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval kernelCSeries q = nomeKernelC q := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  rw [kernelCSeries, nomeSeriesEval_add
    ((kernelCFirstSeries_bound thetaFourSeries_bound).add (kernelCSecondSeries_bound thetaFourSeries_bound _))
    (kernelCThirdSeries_bound _) h, nomeSeriesEval_add (kernelCFirstSeries_bound thetaFourSeries_bound)
    (kernelCSecondSeries_bound thetaFourSeries_bound _) h,
    nomeKernelCFirstSeries_eval thetaFourSeries_bound hq,
    nomeKernelCSecondSeries_eval thetaFourSeries_bound _ hq, nomeKernelCThirdSeries_eval _ hq,
    thetaFourSeries_eval hq, nomeKernelC]
  ring

theorem nomeKernelESeries_eval {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval kernelESeries q = nomeKernelE q := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  rw [kernelESeries, nomeSeriesEval_add (kernelEFirstSeries_bound thetaFourSeries_bound _)
    (kernelESecondSeries_bound _) h, nomeKernelEFirstSeries_eval thetaFourSeries_bound _ hq,
    nomeKernelESecondSeries_eval _ hq, thetaFourSeries_eval hq, nomeKernelE]
  ring

theorem nomeKernelPSeries_eval {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval kernelPSeries q = nomeKernelP q := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  rw [kernelPSeries, nomeSeriesEval_mul (tauSeries_bound.pow 2) chiSeries_bound h,
    nomeSeriesEval_pow tauSeries_bound h, tauSeries_eval hq, chiSeries_eval hq, nomeKernelP]

theorem nomeKernelCMajorantSeries_eval {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval kernelCMajorantSeries q =
      nomeTau q^3 * (thetaThreeNome q^4 + thetaTwoNome q^4) * thetaThreeNome q^8 +
      3 * nomeChi q * (nomeChi q^2 + nomeTau q^2 * thetaThreeNome q^8) +
      256*q*nomeTau q^4*nomeChi q := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  rw [kernelCMajorantSeries, nomeSeriesEval_add
    ((kernelCFirstSeries_bound thetaThreeSeries_bound).add (kernelCSecondSeries_bound thetaThreeSeries_bound _))
    (kernelCThirdSeries_bound _) h, nomeSeriesEval_add (kernelCFirstSeries_bound thetaThreeSeries_bound)
    (kernelCSecondSeries_bound thetaThreeSeries_bound _) h,
    nomeKernelCFirstSeries_eval thetaThreeSeries_bound hq,
    nomeKernelCSecondSeries_eval thetaThreeSeries_bound _ hq, nomeKernelCThirdSeries_eval _ hq,
    thetaThreeSeries_eval hq, one_mul, one_mul]

theorem nomeKernelEMajorantSeries_eval {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    nomeSeriesEval kernelEMajorantSeries q =
      6 * nomeTau q * (3*nomeChi q^2 + nomeTau q^2 * thetaThreeNome q^8) +
        512*q*nomeTau q^5 := by
  have h : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  rw [kernelEMajorantSeries, nomeSeriesEval_add (kernelEFirstSeries_bound thetaThreeSeries_bound _)
    (kernelESecondSeries_bound _) h, nomeKernelEFirstSeries_eval thetaThreeSeries_bound _ hq,
    nomeKernelESecondSeries_eval _ hq, thetaThreeSeries_eval hq, one_mul, one_mul]

private theorem CoefficientMajorant.const_abs (x : ℝ) : CoefficientMajorant (PowerSeries.C x) (PowerSeries.C |x|) := by
  intro n
  by_cases h : n = 0 <;> simp [coeff_C, h]

theorem kernelCSeries_majorant : CoefficientMajorant kernelCSeries kernelCMajorantSeries := by
  have hτ := CoefficientMajorant.of_nonnegative tauSeries_nonneg
  have hχ := CoefficientMajorant.of_nonnegative chiSeries_nonneg
  have hθ := CoefficientMajorant.of_nonnegative thetaThreeSeries_nonneg
  have h₂ := CoefficientMajorant.of_nonnegative thetaTwoFourthSeries_nonneg
  have h₁ := CoefficientMajorant.const_abs (-1)
  have h256 := CoefficientMajorant.const_abs (-1 * 256)
  norm_num at h₁ h256
  have ha := (((hτ.pow 3).mul ((hθ.pow 4).add h₂)).mul (thetaFourSeries_majorant.pow 8))
  have hb := (((CoefficientMajorant.C (by norm_num : (0:ℝ) ≤ 3)).mul hχ).mul
    ((hχ.pow 2).add (h₁.mul ((hτ.pow 2).mul (thetaFourSeries_majorant.pow 8)))))
  have hc := ((h256.mul CoefficientMajorant.X).mul (hτ.pow 4)).mul hχ
  simpa only [kernelCSeries, kernelCMajorantSeries, kernelCFirstSeries, kernelCSecondSeries,
    kernelCThirdSeries, map_neg, map_one, one_mul, neg_mul] using (ha.add hb).add hc

theorem kernelESeries_majorant : CoefficientMajorant kernelESeries kernelEMajorantSeries := by
  have hτ := CoefficientMajorant.of_nonnegative tauSeries_nonneg
  have hχ := CoefficientMajorant.of_nonnegative chiSeries_nonneg
  have h₁ := CoefficientMajorant.const_abs (-1)
  have h512 := CoefficientMajorant.const_abs (-1 * 512)
  norm_num at h₁ h512
  have h₃ := CoefficientMajorant.C (by norm_num : (0:ℝ) ≤ 3)
  have ha := (((CoefficientMajorant.C (by norm_num : (0:ℝ) ≤ 6)).mul hτ).mul
    ((h₃.mul (hχ.pow 2)).add (h₁.mul ((hτ.pow 2).mul (thetaFourSeries_majorant.pow 8)))))
  have hb := (h512.mul CoefficientMajorant.X).mul (hτ.pow 5)
  simpa only [kernelESeries, kernelEMajorantSeries, kernelEFirstSeries, kernelESecondSeries,
    map_neg, map_one, one_mul, neg_mul] using ha.add hb

theorem kernelPSeries_majorant : CoefficientMajorant kernelPSeries kernelPSeries :=
  ((CoefficientMajorant.of_nonnegative tauSeries_nonneg).pow 2).mul
    (CoefficientMajorant.of_nonnegative chiSeries_nonneg)

end
end PersymmetricExtremals.Chains.SineContinuum
