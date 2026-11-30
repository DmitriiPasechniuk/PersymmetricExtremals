import PersymmetricExtremals.Chains.SineContinuum.RealLegendreQ
import PersymmetricExtremals.Chains.SineContinuum.LegendreCompleteness
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The complex Neumann integral and the polynomial part of its logarithmic representation. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Polynomial Complex Set MeasureTheory Filter
open scoped Interval Topology

/-- The complex continuation of the article's first-kind polynomial. -/
def complexLegendre (n : ℕ) (z : ℂ) : ℂ :=
  ((legendrePolynomial n).map Complex.ofRealHom).eval z

theorem complexLegendre_ofReal (n : ℕ) (t : ℝ) :
    complexLegendre n (t:ℂ) = (legendre n t : ℂ) := by
  rw [complexLegendre, ← legendrePolynomial_eval, eval_map]
  exact Polynomial.eval₂_at_apply (p := legendrePolynomial n) Complex.ofRealHom t

/-- The open complex plane cut along the ordinary Legendre interval. -/
def legendreCutDomain : Set ℂ := ((fun t : ℝ => (t:ℂ)) '' Icc (-1:ℝ) 1)ᶜ

theorem legendreCutDomain_isOpen : IsOpen legendreCutDomain :=
  (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl

theorem legendreCut_ne_ofReal {z : ℂ} (hz : z ∈ legendreCutDomain)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : z ≠ (t:ℂ) := by
  intro e
  exact hz ⟨t,ht,e.symm⟩

/-- The complex Neumann integral in the normalization of the article. -/
def complexLegendreQ (n : ℕ) (z : ℂ) : ℂ :=
  (1/2 : ℂ) * ∫ t in (-1:ℝ)..1, complexLegendre n t/(z-(t:ℂ))

private theorem iNegOneOne : uIcc (-1:ℝ) 1 = Icc (-1:ℝ) 1 :=
  uIcc_of_le (by norm_num)

private theorem logRatio_in_slit {z : ℂ} (hz : z ∈ legendreCutDomain)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : (z-(t:ℂ))/(z-1) ∈ Complex.slitPlane := by
  have h1 : z-1 ≠ 0 := sub_ne_zero.mpr (legendreCut_ne_ofReal hz (t := 1) (by norm_num))
  by_cases him : z.im = 0
  · have ze : z = (z.re:ℂ) := Complex.ext (by simp) (by simpa using him)
    have hreach : z.re ∉ Icc (-1:ℝ) 1 := fun hr => legendreCut_ne_ofReal hz hr ze
    have hp : 0 < (z.re-t)/(z.re-1) := by
      rcases lt_or_ge z.re (-1:ℝ) with hneg | hle
      · exact div_pos_of_neg_of_neg (sub_neg.mpr (hneg.trans_le ht.1)) (by linarith)
      · have hgt : 1 < z.re := lt_of_not_ge (fun h => hreach ⟨hle,h⟩)
        exact div_pos (sub_pos.mpr (ht.2.trans_lt hgt)) (sub_pos.mpr hgt)
    have he : (z-(t:ℂ))/(z-1) = (Complex.ofReal ((z.re-t)/(z.re-1))) := by
      simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, ← ze]
    rw [he]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rwa [Complex.ofReal_re]))
  · by_cases h : t=1
    · rw [h, Complex.ofReal_one, div_self h1]
      exact Complex.one_mem_slitPlane
    · refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      have he : ((z-(t:ℂ))/(z-1)).im = (t-1)*z.im/Complex.normSq (z-1) := by
        rw [Complex.div_im]
        simp only [sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im, sub_zero]
        ring
      rw [he]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h) him)
        (fun hn => h1 (Complex.normSq_eq_zero.mp hn))

theorem complexLegendreRatio_inSlit {z : ℂ} (hz : z ∈ legendreCutDomain) :
    (z+1)/(z-1) ∈ Complex.slitPlane := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add] using
    (logRatio_in_slit hz (t := -1) (by norm_num))

private theorem neumann_scalar_integral {z : ℂ} (hz : z ∈ legendreCutDomain) :
    (∫ t in (-1:ℝ)..1, (z-(t:ℂ))⁻¹) = Complex.log ((z+1)/(z-1)) := by
  have hz1 : z-1 ≠ 0 :=
    sub_ne_zero.mpr (legendreCut_ne_ofReal hz (t := 1) (by norm_num))
  let F (t : ℝ) := -Complex.log ((z-(t:ℂ))/(z-1))
  have hd (t : ℝ) (ht : t ∈ [[(-1 : ℝ), 1]]) :
      HasDerivAt F ((z-(t:ℂ))⁻¹) t := by
    rw [iNegOneOne] at ht
    have hinner : HasDerivAt (fun x : ℝ => z-(x:ℂ)) (-1) t := by
      have he : (fun _ : ℝ => z) - ⇑Complex.ofRealCLM = (fun x : ℝ => z-(x:ℂ)) := by
        funext x
        simp [Pi.sub_apply, Complex.ofRealCLM_apply]
      rw [← he]
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, zero_sub] using
        (hasDerivAt_const t z).sub Complex.ofRealCLM.hasDerivAt
    have hc := ((Complex.hasDerivAt_log (logRatio_in_slit hz ht)).comp t
      (hinner.div_const (z-1))).neg
    have hbase : HasDerivAt F _ t := hc
    apply hbase.congr_deriv
    field_simp [hz1, sub_ne_zero.mpr (legendreCut_ne_ofReal hz ht)]
  have hcont : ContinuousOn (fun t : ℝ => (z-(t:ℂ))⁻¹) [[(-1 : ℝ), 1]] := by
    rw [iNegOneOne]
    exact (continuous_const.sub Complex.continuous_ofReal).continuousOn.inv₀
      (fun t ht => sub_ne_zero.mpr (legendreCut_ne_ofReal hz ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  simp only [F, Complex.ofReal_one, div_self hz1, Complex.log_one, neg_zero,
    Complex.ofReal_neg, sub_neg_eq_add, zero_add]

private def remainderPolynomial (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (p.natDegree+1), ∑ i ∈ Finset.range j,
    C ((1/2)*p.coeff j*(∫ t in (-1:ℝ)..1, t^i)) * X^(j-1-i)

/-- The polynomial (w_n) subtracted from the logarithmic term. -/
def legendreLogRemainder (n : ℕ) : Polynomial ℝ := remainderPolynomial (legendrePolynomial n)

private theorem polynomial_divided_difference (p : Polynomial ℂ) (z w : ℂ) :
    (∑ j ∈ Finset.range (p.natDegree+1), ∑ i ∈ Finset.range j,
      p.coeff j * w^i * z^(j-1-i)) * (z-w) = p.eval z-p.eval w := by
  have evalid (u : ℂ) : p.eval u = ∑ j ∈ Finset.range (p.natDegree+1), p.coeff j*u^j := by
    conv_lhs => rw [as_sum_range p]
    simp only [eval_finsetSum, eval_monomial]
  rw [evalid z, evalid w, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have h := geom_sum₂_mul w z j
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  linear_combination -p.coeff j*h


private def remainderIntegrand (p : Polynomial ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (p.natDegree+1), ∑ i ∈ Finset.range j,
    (p.coeff j:ℂ) * (t:ℂ)^i * z^(j-1-i)

private theorem remainderIntegrand_continuous (p : Polynomial ℝ) (z : ℂ) :
    Continuous (remainderIntegrand p z) := by
  unfold remainderIntegrand
  fun_prop

private theorem remainder_eval (p : Polynomial ℝ) (z : ℂ) :
    ((remainderPolynomial p).map Complex.ofRealHom).eval z =
      (1/2 : ℂ) * ∫ t in (-1:ℝ)..1, remainderIntegrand p z t := by
  unfold remainderPolynomial remainderIntegrand
  rw [eval_map]
  change eval₂RingHom Complex.ofRealHom z _ = _
  have hEval (r : Polynomial ℝ) : eval₂RingHom Complex.ofRealHom z r = r.eval₂ Complex.ofRealHom z := rfl
  simp only [map_sum, map_mul, map_pow]
  simp only [hEval, eval₂_C, eval₂_X]
  rw [intervalIntegral.integral_finsetSum
      (f := fun j (t : ℝ) => ∑ i ∈ Finset.range j, (p.coeff j:ℂ)*(t:ℂ)^i*z^(j-1-i))
      (fun j _ => by apply Continuous.intervalIntegrable; fun_prop), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum
      (f := fun i (t : ℝ) => (p.coeff j:ℂ)*(t:ℂ)^i*z^(j-1-i))
      (fun i _ => by apply Continuous.intervalIntegrable; fun_prop), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have hInt : (∫ t in (-1:ℝ)..1, (t:ℂ)^i) = Complex.ofReal (∫ t in (-1:ℝ)..1, t^i) := by
    simp_rw [← Complex.ofReal_pow]
    exact intervalIntegral.integral_ofReal
  rw [hInt]
  norm_num [Complex.ofRealHom]
  ring

theorem complexLegendreQ_logarithm (n : ℕ) {z : ℂ} (hz : z ∈ legendreCutDomain) :
    complexLegendreQ n z =
      (1/2:ℂ)*complexLegendre n z*Complex.log ((z+1)/(z-1)) -
        ((legendreLogRemainder n).map Complex.ofRealHom).eval z := by
  have hquot (t : ℝ) (ht : t ∈ [[(-1:ℝ),1]]) :
      complexLegendre n t/(z-(t:ℂ)) =
        complexLegendre n z*(z-(t:ℂ))⁻¹ - remainderIntegrand (legendrePolynomial n) z t := by
    have h := polynomial_divided_difference ((legendrePolynomial n).map Complex.ofRealHom) z (t:ℂ)
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective] at h
    simp only [coeff_map, Complex.ofRealHom] at h
    rw [iNegOneOne] at ht
    have hden : z-(t:ℂ) ≠ 0 := sub_ne_zero.mpr (legendreCut_ne_ofReal hz ht)
    change remainderIntegrand (legendrePolynomial n) z t * (z-(t:ℂ)) =
      complexLegendre n z-complexLegendre n t at h
    apply (div_eq_iff hden).2
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ hden, mul_one]
    linear_combination h
  have hc : ContinuousOn (fun t : ℝ => (z-(t:ℂ))⁻¹) [[(-1:ℝ),1]] := by
    rw [iNegOneOne]
    exact (continuous_const.sub Complex.continuous_ofReal).continuousOn.inv₀
      (fun t ht => sub_ne_zero.mpr (legendreCut_ne_ofReal hz ht))
  rw [complexLegendreQ, intervalIntegral.integral_congr hquot,
    intervalIntegral.integral_sub (hc.const_mul _ |>.intervalIntegrable)
      ((remainderIntegrand_continuous _ _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, neumann_scalar_integral hz, legendreLogRemainder,
    remainder_eval]
  ring

theorem complexLegendreQ_ofReal (n : ℕ) (z : ℝ) :
    complexLegendreQ n (z:ℂ) = (realLegendreQ n z:ℂ) := by
  rw [complexLegendreQ, realLegendreQ_formula]
  simp_rw [complexLegendre_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  rw [intervalIntegral.integral_ofReal]
  norm_num

end

end PersymmetricExtremals.Chains.SineContinuum
