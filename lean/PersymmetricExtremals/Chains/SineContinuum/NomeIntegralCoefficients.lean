import PersymmetricExtremals.Chains.SineContinuum.NomeKernelBounds

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open PowerSeries Set
open scoped Classical

/-- The real coefficients are the image of an integral formal power series. -/
def IntegralNomeCoefficients (f : PowerSeries ℝ) : Prop :=
  ∃ g : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℝ) g = f

private theorem IntegralNomeCoefficients.constant (k : ℤ) :
    IntegralNomeCoefficients (C (k : ℝ)) :=
  ⟨C k, by simp⟩

private theorem IntegralNomeCoefficients.variable :
    IntegralNomeCoefficients (X : PowerSeries ℝ) :=
  ⟨X, by simp⟩

private theorem IntegralNomeCoefficients.add {f g : PowerSeries ℝ}
    (hf : IntegralNomeCoefficients f) (hg : IntegralNomeCoefficients g) :
    IntegralNomeCoefficients (f+g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a+b, by rw [map_add]⟩

private theorem IntegralNomeCoefficients.mul {f g : PowerSeries ℝ}
    (hf : IntegralNomeCoefficients f) (hg : IntegralNomeCoefficients g) :
    IntegralNomeCoefficients (f*g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a*b, by rw [map_mul]⟩

private theorem IntegralNomeCoefficients.pow {f : PowerSeries ℝ} (hf : IntegralNomeCoefficients f)
    (n : ℕ) : IntegralNomeCoefficients (f^n) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨a^n, by rw [map_pow]⟩

private theorem IntegralNomeCoefficients.euler {f : PowerSeries ℝ} (hf : IntegralNomeCoefficients f) :
    IntegralNomeCoefficients (nomeSeriesEuler f) := by
  obtain ⟨a, rfl⟩ := hf
  refine ⟨mk (fun n => (n : ℤ)*coeff n a), ?_⟩
  ext n
  simp [coeff_map]

private theorem integer_exponent_series (e : ℕ → ℕ) (w : ℕ → ℤ) :
    IntegralNomeCoefficients (exponentPowerSeries e (fun n => (w n : ℝ))) := by
  refine ⟨mk (fun n => if n ∈ Set.range e then w n else 0), ?_⟩
  ext n
  rw [coeff_map, coeff_mk, coeff_exponentPowerSeries]
  split <;> simp

private theorem integer_sigma_series : IntegralNomeCoefficients sigmaSeries := by
  simpa only [sigmaSeries, Int.cast_one] using integer_exponent_series (fun n => n*(n+1)) (fun _ => 1)

private theorem integer_thetaThree_series : IntegralNomeCoefficients thetaThreeSeries := by
  have h := (IntegralNomeCoefficients.constant 1).add ((IntegralNomeCoefficients.constant 2).mul
    (integer_exponent_series (fun n => (n+1)^2) (fun _ => 1)))
  simpa only [thetaThreeSeries, Int.cast_one, Int.cast_ofNat] using h

private theorem integer_thetaFour_series : IntegralNomeCoefficients thetaFourSeries := by
  have h := (IntegralNomeCoefficients.constant 1).add ((IntegralNomeCoefficients.constant 2).mul
    (integer_exponent_series (fun n => (n+1)^2) (fun n => (-1:ℤ)^n)))
  simpa only [thetaFourSeries, Int.cast_one, Int.cast_ofNat, Int.cast_pow, Int.cast_neg] using h

private theorem integer_thetaTwoFourth_series : IntegralNomeCoefficients thetaTwoFourthSeries := by
  have h := ((IntegralNomeCoefficients.constant 16).mul IntegralNomeCoefficients.variable).mul
    (integer_sigma_series.pow 4)
  simpa only [thetaTwoFourthSeries, Int.cast_ofNat] using h

private theorem integer_tau_series : IntegralNomeCoefficients tauSeries :=
  (integer_sigma_series.pow 2).mul (integer_thetaThree_series.pow 2)

private theorem integer_chi_series : IntegralNomeCoefficients chiSeries := by
  simpa only [chiSeries, Int.cast_ofNat] using
    integer_tau_series.add ((IntegralNomeCoefficients.constant 2).mul integer_tau_series.euler)

theorem nome_kernel_coefficients_integer :
    (∀ n : ℕ, ∃ z : ℤ, coeff n kernelCSeries = z) ∧
    (∀ n : ℕ, ∃ z : ℤ, coeff n kernelESeries = z) ∧
    (∀ n : ℕ, ∃ z : ℤ, coeff n kernelPSeries = z) := by
  have hτ := integer_tau_series
  have hχ := integer_chi_series
  have h₁ := ((hτ.pow 3).mul ((integer_thetaThree_series.pow 4).add integer_thetaTwoFourth_series)).mul
    (integer_thetaFour_series.pow 8)
  have h₂ := ((IntegralNomeCoefficients.constant 3).mul hχ).mul
    ((hχ.pow 2).add ((IntegralNomeCoefficients.constant (-1)).mul
      ((hτ.pow 2).mul (integer_thetaFour_series.pow 8))))
  have h₃ := (((IntegralNomeCoefficients.constant (-256)).mul IntegralNomeCoefficients.variable).mul
    (hτ.pow 4)).mul hχ
  have h₄ := ((IntegralNomeCoefficients.constant 6).mul hτ).mul
    (((IntegralNomeCoefficients.constant 3).mul (hχ.pow 2)).add
      ((IntegralNomeCoefficients.constant (-1)).mul ((hτ.pow 2).mul (integer_thetaFour_series.pow 8))))
  have h₅ := ((IntegralNomeCoefficients.constant (-512)).mul IntegralNomeCoefficients.variable).mul
    (hτ.pow 5)
  have hc : IntegralNomeCoefficients kernelCSeries := by
    simpa only [kernelCSeries, kernelCFirstSeries, kernelCSecondSeries, kernelCThirdSeries,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one, neg_mul, one_mul] using (h₁.add h₂).add h₃
  have he : IntegralNomeCoefficients kernelESeries := by
    simpa only [kernelESeries, kernelEFirstSeries, kernelESecondSeries,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one, neg_mul, one_mul] using h₄.add h₅
  have hp : IntegralNomeCoefficients kernelPSeries := (hτ.pow 2).mul hχ
  have H {f : PowerSeries ℝ} (h : IntegralNomeCoefficients f) (n : ℕ) :
      ∃ z : ℤ, coeff n f = z := by
    obtain ⟨g, rfl⟩ := h
    exact ⟨coeff n g, by rw [coeff_map]; rfl⟩
  exact ⟨H hc, H he, H hp⟩

end
end PersymmetricExtremals.Chains.SineContinuum
