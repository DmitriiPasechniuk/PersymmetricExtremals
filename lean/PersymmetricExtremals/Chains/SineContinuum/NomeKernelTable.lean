import PersymmetricExtremals.Chains.SineContinuum.NomeKernelSeries

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open PowerSeries
open scoped Classical

/-- The coefficients through degree two, in ascending order. -/
def nomeCoefficientsThroughTwo (f : PowerSeries ℝ) : ℝ × ℝ × ℝ :=
  (coeff 0 f, coeff 1 f, coeff 2 f)

private theorem coeff_zero_product (f g : PowerSeries ℝ) :
    coeff 0 (f*g) = coeff 0 f*coeff 0 g := by
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

private theorem coeff_one_product (f g : PowerSeries ℝ) :
    coeff 1 (f*g) = coeff 0 f*coeff 1 g + coeff 1 f*coeff 0 g := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ]

private theorem coeff_two_product (f g : PowerSeries ℝ) :
    coeff 2 (f*g) = coeff 0 f*coeff 2 g + coeff 1 f*coeff 1 g + coeff 2 f*coeff 0 g := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, add_assoc]

private theorem triangular_one_absent : (1 : ℕ) ∉ Set.range (fun n : ℕ => n*(n+1)) := by
  rintro ⟨k, hk⟩
  change k*(k+1) = 1 at hk
  cases k
  · omega
  · nlinarith

private theorem square_zero_absent : (0 : ℕ) ∉ Set.range (fun n : ℕ => (n+1)^2) := by
  rintro ⟨k, hk⟩
  change (k+1)^2 = 0 at hk
  exact (Nat.ne_of_gt (pow_pos (by omega : 0 < k+1) 2)) hk

private theorem square_two_absent : (2 : ℕ) ∉ Set.range (fun n : ℕ => (n+1)^2) := by
  rintro ⟨k, hk⟩
  change (k+1)^2 = 2 at hk
  cases k
  · omega
  · rename_i k
    have h : (2:ℕ)^2 ≤ (k+1+1)^2 := Nat.pow_le_pow_left (by omega) 2
    omega

private theorem sigma_coeffs :
    coeff 0 sigmaSeries = 1 ∧ coeff 1 sigmaSeries = 0 ∧ coeff 2 sigmaSeries = 1 := by
  have h₀ : (0:ℕ) ∈ Set.range (fun n : ℕ => n*(n+1)) := ⟨0, rfl⟩
  have h₂ : (2:ℕ) ∈ Set.range (fun n : ℕ => n*(n+1)) := ⟨1, rfl⟩
  simp only [sigmaSeries, coeff_exponentPowerSeries, ite_eq_left h₀,
    ite_eq_right triangular_one_absent, ite_eq_left h₂, and_self]

private theorem thetaThree_coeffs :
    coeff 0 thetaThreeSeries = 1 ∧ coeff 1 thetaThreeSeries = 2 ∧ coeff 2 thetaThreeSeries = 0 := by
  have h₁ : (1:ℕ) ∈ Set.range (fun n : ℕ => (n+1)^2) := ⟨0, rfl⟩
  simp only [thetaThreeSeries, map_add, coeff_C_mul, coeff_C, coeff_exponentPowerSeries,
    ite_eq_right square_zero_absent, ite_eq_left h₁, ite_eq_right square_two_absent]
  norm_num

private theorem thetaFour_coeffs :
    coeff 0 thetaFourSeries = 1 ∧ coeff 1 thetaFourSeries = -2 ∧ coeff 2 thetaFourSeries = 0 := by
  have h₁ : (1:ℕ) ∈ Set.range (fun n : ℕ => (n+1)^2) := ⟨0, rfl⟩
  simp only [thetaFourSeries, map_add, coeff_C_mul, coeff_C, coeff_exponentPowerSeries,
    ite_eq_right square_zero_absent, ite_eq_left h₁, ite_eq_right square_two_absent]
  norm_num

local macro "compute_nome_coefficients" : tactic =>
  `(tactic|
    norm_num [-coeff_zero_eq_constantCoeff, nomeCoefficientsThroughTwo, kernelCSeries, kernelCMajorantSeries, kernelCFirstSeries,
      kernelCSecondSeries, kernelCThirdSeries, kernelESeries, kernelEMajorantSeries,
      kernelEFirstSeries, kernelESecondSeries, kernelPSeries, thetaTwoFourthSeries, tauSeries,
      chiSeries, pow_succ, coeff_zero_product, coeff_one_product, coeff_two_product,
      coeff_X, coeff_C, coeff_one, sigma_coeffs.1, sigma_coeffs.2.1, sigma_coeffs.2.2,
      thetaThree_coeffs.1, thetaThree_coeffs.2.1, thetaThree_coeffs.2.2,
      thetaFour_coeffs.1, thetaFour_coeffs.2.1, thetaFour_coeffs.2.2])

theorem nome_seed_coefficients :
    nomeCoefficientsThroughTwo sigmaSeries = (1,0,1) ∧
    nomeCoefficientsThroughTwo thetaThreeSeries = (1,2,0) ∧
    nomeCoefficientsThroughTwo thetaFourSeries = (1,-2,0) ∧
    nomeCoefficientsThroughTwo thetaTwoFourthSeries = (0,16,0) := by
  compute_nome_coefficients

theorem nome_c_first_coefficients :
    nomeCoefficientsThroughTwo (kernelCFirstSeries thetaFourSeries) = (1,20,-86) ∧
    nomeCoefficientsThroughTwo (kernelCFirstSeries thetaThreeSeries) = (1,52,1066) := by
  compute_nome_coefficients

theorem nome_c_second_coefficients :
    nomeCoefficientsThroughTwo (kernelCSecondSeries (-1) thetaFourSeries) = (0,96,1728) ∧
    nomeCoefficientsThroughTwo (kernelCSecondSeries 1 thetaThreeSeries) = (6,216,3324) := by
  compute_nome_coefficients

theorem nome_c_third_coefficients :
    nomeCoefficientsThroughTwo (kernelCThirdSeries (-1)) = (0,-256,-7168) ∧
    nomeCoefficientsThroughTwo (kernelCThirdSeries 1) = (0,256,7168) := by
  compute_nome_coefficients

theorem nome_c_coefficients :
    nomeCoefficientsThroughTwo kernelCSeries = (1,-140,-5526) ∧
    nomeCoefficientsThroughTwo kernelCMajorantSeries = (7,524,11558) := by
  compute_nome_coefficients

theorem nome_e_first_coefficients :
    nomeCoefficientsThroughTwo (kernelEFirstSeries (-1) thetaFourSeries) = (12,528,5592) ∧
    nomeCoefficientsThroughTwo (kernelEFirstSeries 1 thetaThreeSeries) = (24,672,7728) := by
  compute_nome_coefficients

theorem nome_e_second_coefficients :
    nomeCoefficientsThroughTwo (kernelESecondSeries (-1)) = (0,-512,-10240) ∧
    nomeCoefficientsThroughTwo (kernelESecondSeries 1) = (0,512,10240) := by
  compute_nome_coefficients

theorem nome_e_coefficients :
    nomeCoefficientsThroughTwo kernelESeries = (12,16,-4648) ∧
    nomeCoefficientsThroughTwo kernelEMajorantSeries = (24,1184,17968) := by
  compute_nome_coefficients

theorem nome_p_coefficients : nomeCoefficientsThroughTwo kernelPSeries = (1,20,154) := by
  compute_nome_coefficients

end
end PersymmetricExtremals.Chains.SineContinuum
