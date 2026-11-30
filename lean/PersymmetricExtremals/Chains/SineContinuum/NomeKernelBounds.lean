import PersymmetricExtremals.Chains.SineContinuum.NomeKernelTable

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open PowerSeries Real Set Filter
open scoped Topology

def nomeKernelRadius : ℝ := 1/72

theorem nomeKernelRadius_mem : nomeKernelRadius ∈ Ioo (0:ℝ) 1 := by
  constructor <;> norm_num [nomeKernelRadius]

private theorem kernelC_coeffs : (coeff 0 kernelCSeries = 1 ∧ coeff 1 kernelCSeries = -140 ∧
    coeff 2 kernelCSeries = -5526) ∧ (coeff 0 kernelCMajorantSeries = 7 ∧
    coeff 1 kernelCMajorantSeries = 524 ∧ coeff 2 kernelCMajorantSeries = 11558) := by
  simpa only [nomeCoefficientsThroughTwo, Prod.mk.injEq] using nome_c_coefficients

private theorem kernelE_coeffs : (coeff 0 kernelESeries = 12 ∧ coeff 1 kernelESeries = 16 ∧
    coeff 2 kernelESeries = -4648) ∧ (coeff 0 kernelEMajorantSeries = 24 ∧
    coeff 1 kernelEMajorantSeries = 1184 ∧ coeff 2 kernelEMajorantSeries = 17968) := by
  simpa only [nomeCoefficientsThroughTwo, Prod.mk.injEq] using nome_e_coefficients

private theorem kernelP_coeffs : coeff 0 kernelPSeries = 1 ∧ coeff 1 kernelPSeries = 20 ∧
    coeff 2 kernelPSeries = 154 := by
  simpa only [nomeCoefficientsThroughTwo, Prod.mk.injEq] using nome_p_coefficients

theorem nomeKernel_majorants_at_radius :
    nomeSeriesEval kernelCMajorantSeries nomeKernelRadius < 171/10 ∧
    nomeSeriesEval kernelEMajorantSeries nomeKernelRadius < 447/10 ∧
    nomeSeriesEval kernelPSeries nomeKernelRadius < 33/25 := by
  let q := nomeKernelRadius
  have hq : q ∈ Ioo (0:ℝ) 1 := nomeKernelRadius_mem
  have hqpos : 0 < q := hq.1
  have hden : 0 < 1-q := sub_pos.mpr hq.2
  have hden2 : 0 < 1-q^2 := sub_pos.mpr (pow_lt_one₀ hqpos.le hq.2 (by decide))
  have hqn : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have hτn := (nomeTau_pos_of_mem hq).le
  have hχn : 0 ≤ nomeChi q := by
    rw [← chiSeries_eval hq]
    exact nomeSeriesEval_nonneg chiSeries_nonneg hq.1.le
  have hθn : 0 ≤ thetaThreeNome q := by
    rw [← thetaThreeSeries_eval hq]
    exact nomeSeriesEval_nonneg thetaThreeSeries_nonneg hq.1.le
  have hτ := tau_nome_geometric hq
  have hχ := chi_nome_geometric hq
  have hθ := thetaThree_nome_geometric hq
  have hz : thetaTwoNome q^4 ≤ 16*q*((1-q^2)⁻¹)^4 := by
    rw [← thetaTwoFourthSeries_eval hq, thetaTwoFourthSeries,
      nomeSeriesEval_mul ((polynomialCoefficientBound_C 16).mul polynomialCoefficientBound_X)
        (sigmaSeries_bound.pow 4) hqn,
      nomeSeriesEval_mul (polynomialCoefficientBound_C 16) polynomialCoefficientBound_X hqn,
      nomeSeriesEval_C, nomeSeriesEval_X, nomeSeriesEval_pow sigmaSeries_bound hqn, sigmaSeries_eval]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
      exact zero_le_one.trans (sigma₁_lower hq.1.le hq.2)) (sigma_nome_upper hq.1.le hq.2) _) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [nomeKernelCMajorantSeries_eval hq]
    calc
      _ ≤ (((1-q)⁻¹)^4)^3 * (((1+q)/(1-q))^4 + 16*q*((1-q^2)⁻¹)^4) *
            ((1+q)/(1-q))^8 +
          3*((1+7*q)/(1-q)^5) *
            (((1+7*q)/(1-q)^5)^2 + (((1-q)⁻¹)^4)^2*((1+q)/(1-q))^8) +
          256*q*(((1-q)⁻¹)^4)^4*((1+7*q)/(1-q)^5) := by
        gcongr
      _ < _ := by norm_num [q, nomeKernelRadius]
  · rw [nomeKernelEMajorantSeries_eval hq]
    calc
      _ ≤ 6*((1-q)⁻¹)^4 * (3*((1+7*q)/(1-q)^5)^2 +
            (((1-q)⁻¹)^4)^2*((1+q)/(1-q))^8) +
          512*q*(((1-q)⁻¹)^4)^5 := by gcongr
      _ < _ := by norm_num [q, nomeKernelRadius]
  · rw [nomeKernelPSeries_eval hq, nomeKernelP]
    calc
      _ ≤ (((1-q)⁻¹)^4)^2*((1+7*q)/(1-q)^5) := by gcongr
      _ < _ := by norm_num [q, nomeKernelRadius]

theorem nomeKernel_small_tails :
    nomeSeriesTail kernelCMajorantSeries 3 nomeKernelRadius < 3/5 ∧
    nomeSeriesTail kernelEMajorantSeries 3 nomeKernelRadius < 4/5 ∧
    nomeSeriesTail kernelPSeries 3 nomeKernelRadius < 1/50 := by
  have hq : ‖nomeKernelRadius‖ < 1 := by norm_num [nomeKernelRadius, Real.norm_eq_abs]
  obtain ⟨hc, he, hp⟩ := nomeKernel_majorants_at_radius
  refine ⟨?_,?_,?_⟩
  · rw [nomeSeriesTail_three kernelCMajorantSeries_bound hq,
      kernelC_coeffs.2.1, kernelC_coeffs.2.2.1, kernelC_coeffs.2.2.2]
    norm_num [nomeKernelRadius] at hc ⊢
    linarith
  · rw [nomeSeriesTail_three kernelEMajorantSeries_bound hq,
      kernelE_coeffs.2.1, kernelE_coeffs.2.2.1, kernelE_coeffs.2.2.2]
    norm_num [nomeKernelRadius] at he ⊢
    linarith
  · rw [nomeSeriesTail_three kernelPSeries_bound hq,
      kernelP_coeffs.1, kernelP_coeffs.2.1, kernelP_coeffs.2.2]
    norm_num [nomeKernelRadius] at hp ⊢
    linarith

theorem nomeKernel_value_bounds {q : ℝ} (hq : 0 < q) (hle : q ≤ nomeKernelRadius) :
    nomeKernelC q ≤ 1-140*q ∧ nomeKernelE q ≥ 12-120*q ∧ nomeKernelP q ≤ 1+25*q := by
  obtain ⟨hq₀, hq₁⟩ := nomeKernelRadius_mem
  have hqm : q ∈ Ioo (0:ℝ) 1 := ⟨hq, hle.trans_lt hq₁⟩
  have hnorm : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.le] using hqm.2
  have hc := nomeSeriesTail_le kernelCSeries_bound kernelCMajorantSeries_bound
    kernelCSeries_majorant hq.le hq₀ hq₁ hle 3
  have he := nomeSeriesTail_le kernelESeries_bound kernelEMajorantSeries_bound
    kernelESeries_majorant hq.le hq₀ hq₁ hle 3
  have hp := nomeSeriesTail_le kernelPSeries_bound kernelPSeries_bound
    kernelPSeries_majorant hq.le hq₀ hq₁ hle 3
  obtain ⟨hct, het, hpt⟩ := nomeKernel_small_tails
  have hx := pow_nonneg (div_nonneg hq.le hq₀.le) 3
  have hcc := hc.trans (mul_le_mul_of_nonneg_left hct.le hx)
  have hee := he.trans (mul_le_mul_of_nonneg_left het.le hx)
  have hpp := hp.trans (mul_le_mul_of_nonneg_left hpt.le hx)
  rw [nomeSeriesTail_three kernelCSeries_bound hnorm, nomeKernelCSeries_eval hqm,
    kernelC_coeffs.1.1, kernelC_coeffs.1.2.1, kernelC_coeffs.1.2.2] at hcc
  rw [nomeSeriesTail_three kernelESeries_bound hnorm, nomeKernelESeries_eval hqm,
    kernelE_coeffs.1.1, kernelE_coeffs.1.2.1, kernelE_coeffs.1.2.2] at hee
  rw [nomeSeriesTail_three kernelPSeries_bound hnorm, nomeKernelPSeries_eval hqm,
    kernelP_coeffs.1, kernelP_coeffs.2.1, kernelP_coeffs.2.2] at hpp
  have hq2 := mul_le_mul_of_nonneg_left hle hq.le
  have hq3 := (mul_le_mul_of_nonneg_left hle (sq_nonneg q))
  have hq3' : q^3 ≤ q*nomeKernelRadius^2 := by
    calc
      q^3 = q*(q*q) := by ring
      _ ≤ q*(nomeKernelRadius*nomeKernelRadius) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hle hle hq.le hq₀.le) hq.le
      _ = q*nomeKernelRadius^2 := by ring
  replace hcc := (le_abs_self _).trans hcc
  replace hee := (neg_le_abs _).trans hee
  replace hpp := (le_abs_self _).trans hpp
  norm_num [nomeKernelRadius, div_pow] at hq2 hq3 hq3' hcc hee hpp
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hcc, hq3, sq_nonneg q]
  · nlinarith only [hee, hq2, hq3']
  · nlinarith only [hpp, hq2, hq3']

private theorem nomeSeries_first_bound {f g : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    (hg : PolynomialCoefficientBound g) (h : CoefficientMajorant f g) (a : ℝ → ℝ)
    (ha : ∀ t ∈ Ioo (0:ℝ) 1, nomeSeriesEval f t = a t)
    (ht : nomeSeriesTail g 1 nomeKernelRadius ≤ 1600*nomeKernelRadius)
    {q : ℝ} (hq : 0 < q) (hle : q ≤ nomeKernelRadius/2) :
    |a q - coeff 0 f| ≤ 1600*q ∧ |parameterEuler a q| ≤ 1600*q := by
  obtain ⟨hq₀, hq₁⟩ := nomeKernelRadius_mem
  have hl : q ≤ nomeKernelRadius := by linarith
  have hm : q ∈ Ioo (0:ℝ) 1 := ⟨hq, hl.trans_lt hq₁⟩
  have hnorm : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.le] using hm.2
  have hs := nomeSeriesTail_le hf hg h hq.le hq₀ hq₁ hl 1
  have hd := nomeSeriesEuler_le hf hg h hq.le hq₀ hq₁ hle
  have he : nomeSeriesEval f =ᶠ[𝓝 q] a :=
    (show ∀ᶠ t in 𝓝 q, t ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhds hm.1 hm.2).mono
      fun _ ht => ha _ ht
  have hscaled : (q/nomeKernelRadius)*nomeSeriesTail g 1 nomeKernelRadius ≤ 1600*q := by
    calc
      _ ≤ (q/nomeKernelRadius)*(1600*nomeKernelRadius) :=
        mul_le_mul_of_nonneg_left ht (div_nonneg hq.le hq₀.le)
      _ = _ := by field_simp [hq₀.ne']
  rw [nomeSeriesTail_one hf hnorm, ha _ hm, pow_one] at hs
  rw [nomeSeriesEval_euler hf hnorm, he.deriv_eq] at hd
  exact ⟨hs.trans hscaled, hd.trans hscaled⟩

theorem nomeKernel_first_bounds {q : ℝ} (hq : 0 < q) (hle : q ≤ nomeKernelRadius/2) :
    |nomeKernelC q-1| ≤ 1600*q ∧ |nomeKernelE q-12| ≤ 1600*q ∧
    |parameterEuler nomeKernelC q| ≤ 1600*q ∧ |parameterEuler nomeKernelE q| ≤ 1600*q ∧
    |parameterEuler nomeKernelP q| ≤ 1600*q := by
  have hn : ‖nomeKernelRadius‖ < 1 := by norm_num [nomeKernelRadius, Real.norm_eq_abs]
  obtain ⟨hc, he, hp⟩ := nomeKernel_majorants_at_radius
  have hC : nomeSeriesTail kernelCMajorantSeries 1 nomeKernelRadius ≤ 1600*nomeKernelRadius := by
    rw [nomeSeriesTail_one kernelCMajorantSeries_bound hn, kernelC_coeffs.2.1]
    norm_num [nomeKernelRadius] at hc ⊢
    linarith
  have hE : nomeSeriesTail kernelEMajorantSeries 1 nomeKernelRadius ≤ 1600*nomeKernelRadius := by
    rw [nomeSeriesTail_one kernelEMajorantSeries_bound hn, kernelE_coeffs.2.1]
    norm_num [nomeKernelRadius] at he ⊢
    linarith
  have hP : nomeSeriesTail kernelPSeries 1 nomeKernelRadius ≤ 1600*nomeKernelRadius := by
    rw [nomeSeriesTail_one kernelPSeries_bound hn, kernelP_coeffs.1]
    norm_num [nomeKernelRadius] at hp ⊢
    linarith
  have hcc := nomeSeries_first_bound kernelCSeries_bound kernelCMajorantSeries_bound kernelCSeries_majorant
    nomeKernelC (fun _ => nomeKernelCSeries_eval) hC hq hle
  have hee := nomeSeries_first_bound kernelESeries_bound kernelEMajorantSeries_bound kernelESeries_majorant
    nomeKernelE (fun _ => nomeKernelESeries_eval) hE hq hle
  have hpp := nomeSeries_first_bound kernelPSeries_bound kernelPSeries_bound kernelPSeries_majorant
    nomeKernelP (fun _ => nomeKernelPSeries_eval) hP hq hle
  rw [kernelC_coeffs.1.1] at hcc
  rw [kernelE_coeffs.1.1] at hee
  exact ⟨hcc.1, hee.1, hcc.2, hee.2, hpp.2⟩

end
end PersymmetricExtremals.Chains.SineContinuum
