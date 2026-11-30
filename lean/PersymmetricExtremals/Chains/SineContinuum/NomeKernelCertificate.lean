import PersymmetricExtremals.Chains.SineContinuum.AxisNomeSmallSign
import PersymmetricExtremals.Chains.SineContinuum.NomeIntegralCoefficients

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set PowerSeries

theorem thetaTwoFourthSeries_geometric_majorant :
    CoefficientMajorant thetaTwoFourthSeries (C 16 * X * geometricEvenNomeSeries^4) :=
  ((CoefficientMajorant.C (by norm_num)).mul CoefficientMajorant.X).mul
    (sigmaSeries_geometric_majorant.pow 4)

theorem thetaTwoFourthQuotientSeries_nonneg (n : ℕ) :
    0 ≤ coeff n (C 16 * sigmaSeries^4) :=
  ((CoefficientMajorant.C (by norm_num)).mul
    ((CoefficientMajorant.of_nonnegative sigmaSeries_nonneg).pow 4)).nonneg n

theorem thetaTwoFourthQuotientSeries_eval {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    nomeSeriesEval (C 16 * sigmaSeries^4) q = thetaTwoNome q^4/q := by
  have hnorm : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have h := thetaTwoFourthSeries_eval hq
  rw [thetaTwoFourthSeries,
    nomeSeriesEval_mul ((polynomialCoefficientBound_C 16).mul polynomialCoefficientBound_X)
      (sigmaSeries_bound.pow 4) hnorm,
    nomeSeriesEval_mul (polynomialCoefficientBound_C 16) polynomialCoefficientBound_X hnorm,
    nomeSeriesEval_C, nomeSeriesEval_X] at h
  rw [nomeSeriesEval_mul (polynomialCoefficientBound_C 16) (sigmaSeries_bound.pow 4) hnorm,
    nomeSeriesEval_C, ← h]
  field_simp [hq.1.ne']

theorem nomeKernel_small_tail_comparisons :
    nomeSeriesTail kernelCMajorantSeries 3 nomeKernelRadius / nomeKernelRadius^2 < 5526 ∧
    4648*nomeKernelRadius + nomeSeriesTail kernelEMajorantSeries 3 nomeKernelRadius / nomeKernelRadius < 136 ∧
    154*nomeKernelRadius + nomeSeriesTail kernelPSeries 3 nomeKernelRadius / nomeKernelRadius < 5 ∧
    (nomeSeriesEval kernelCMajorantSeries nomeKernelRadius-7)/nomeKernelRadius < 1600 ∧
    (nomeSeriesEval kernelEMajorantSeries nomeKernelRadius-24)/nomeKernelRadius < 1600 ∧
    (nomeSeriesEval kernelPSeries nomeKernelRadius-1)/nomeKernelRadius < 1600 := by
  obtain ⟨hc,he,hp⟩ := nomeKernel_small_tails
  obtain ⟨hv,hv',hv''⟩ := nomeKernel_majorants_at_radius
  norm_num [nomeKernelRadius] at hc he hp hv hv' hv'' ⊢
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hc,he,hp,hv,hv',hv'']

theorem nomeKernelC_refined_bound {q : ℝ} (hq : 0 < q) (hle : q ≤ nomeKernelRadius) :
    nomeKernelC q ≤ 1-140*q-
      (5526-nomeSeriesTail kernelCMajorantSeries 3 nomeKernelRadius/nomeKernelRadius^2)*q^2 := by
  let ep := nomeSeriesTail kernelCMajorantSeries 3 nomeKernelRadius
  obtain ⟨h₀,h₁⟩ := nomeKernelRadius_mem
  have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨hq,hle.trans_lt h₁⟩
  have hnorm : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.le] using hq'.2
  have ht := nomeSeriesTail_le kernelCSeries_bound kernelCMajorantSeries_bound kernelCSeries_majorant
    hq.le h₀ h₁ hle 3
  have hC : coeff 0 kernelCSeries = 1 ∧ coeff 1 kernelCSeries = -140 ∧ coeff 2 kernelCSeries = -5526 :=
    by simpa only [nomeCoefficientsThroughTwo, Prod.mk.injEq] using nome_c_coefficients.1
  rw [nomeSeriesTail_three kernelCSeries_bound hnorm, nomeKernelCSeries_eval hq',
    hC.1,hC.2.1,hC.2.2] at ht
  have ep0 : 0 ≤ ep := nomeSeriesTail_nonneg kernelCSeries_majorant.nonneg 3 h₀.le
  have hs : (q/nomeKernelRadius)^3*ep ≤ (ep/nomeKernelRadius^2)*q^2 := by
    rw [pow_succ]
    calc
      _ ≤ (q/nomeKernelRadius)^2*1*ep :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((div_le_one h₀).2 hle) (sq_nonneg _)) ep0
      _ = _ := by field_simp [h₀.ne']
  have h := (le_abs_self _).trans (ht.trans hs)
  linarith

theorem axisNomeNumerator_constant_term (ell : ℝ) :
    coeff 0 (C (ell^2-π^2)*kernelCSeries - C ell*kernelESeries + C 24*kernelPSeries) =
      axisNomeNumeratorConstant ell := by
  have hC := congrArg Prod.fst nome_c_coefficients.1
  have hE := congrArg Prod.fst nome_e_coefficients.1
  have hP := congrArg Prod.fst nome_p_coefficients
  change coeff 0 kernelCSeries = 1 at hC
  change coeff 0 kernelESeries = 12 at hE
  change coeff 0 kernelPSeries = 1 at hP
  rw [map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, hC, hE, hP]
  unfold axisNomeNumeratorConstant
  ring

theorem axisNomeNumerator_constant_endpoints :
    axisNomeNumeratorConstant axisEllCutoff = 24-10*axisEllCutoff ∧
    24-10*axisEllCutoff < 0 ∧ axisNomeNumeratorConstant axisEllRootBound = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold axisNomeNumeratorConstant
    nlinarith only [axisEllCutoff_root]
  · linarith [axisEllCutoff_lower]
  · unfold axisNomeNumeratorConstant axisEllRootBound
    nlinarith only [sq_sqrt (show 0 ≤ 12+π^2 by positivity)]

end
end PersymmetricExtremals.Chains.SineContinuum
