import PersymmetricExtremals.Chains.SineContinuum.ComplexLegendreQBoundary
import PersymmetricExtremals.Chains.SineContinuum.LegendrePolynomialBasis
import Mathlib.Analysis.Complex.Liouville

/-! The decay of the Neumann integral and its derivative at infinity. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Polynomial Complex Set MeasureTheory Filter
open scoped Interval Topology

private theorem legendre_orthogonal_of_degree_lt (n : ℕ) (p : Polynomial ℝ)
    (hp : p.degree < n) :
    (∫ t in (0:ℝ)..1, (shifted n).eval t*p.eval t) = 0 := by
  have hI (q : Polynomial ℝ) :
      IntervalIntegrable (fun t => (shifted n).eval t*q.eval t) volume 0 1 :=
    ((shifted n).continuous.mul q.continuous).intervalIntegrable _ _
  let M : Polynomial ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q => ∫ t in (0:ℝ)..1, (shifted n).eval t*q.eval t
      map_add' := by
        intro a b
        simp only [eval_add, mul_add]
        exact intervalIntegral.integral_add (hI a) (hI b)
      map_smul' := by
        intro c q
        simp only [eval_smul, smul_eq_mul, mul_left_comm ((shifted n).eval _)]
        exact intervalIntegral.integral_const_mul _ _ }
  have hspan : Submodule.span ℝ (legendreSequence '' Iio n) ≤ LinearMap.ker M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact legendre_orthogonal (ne_of_gt hj)
  have hpMem : p ∈ Submodule.span ℝ (legendreSequence '' Iio n) := by
    rw [legendreSequence.span_degreeLT
      (fun i _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (legendreSequence.ne_zero i)))]
    exact Polynomial.mem_degreeLT.mpr hp
  exact LinearMap.mem_ker.mp (hspan hpMem)

private theorem legendre_power_moment (n j : ℕ) (hj : j < n) :
    (∫ t in (-1:ℝ)..1, legendre n t*t^j) = 0 := by
  let p : Polynomial ℝ := (1-C 2*X)^j
  have hdeg : (1-C 2*X : Polynomial ℝ).degree = 1 := by
    have h := degree_C_mul_X (show (2:ℝ) ≠ 0 by norm_num)
    rw [degree_sub_eq_right_of_degree_lt (by rw [h]; simp), h]
  have hp : p.degree < n := by
    unfold p
    exact (degree_pow_le (1-C 2*X) j).trans_lt (by rw [hdeg, nsmul_one]; exact_mod_cast hj)
  let f (t : ℝ) := (shifted n).eval t*p.eval t
  have hcomp : (∫ t in (-1:ℝ)..1, f ((-(1/2:ℝ))*t+1/2)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_add f (by norm_num : -(1/2:ℝ) ≠ 0)]
    norm_num
    rw [intervalIntegral.integral_symm, show (∫ t in (0:ℝ)..1, f t) = 0 from
      legendre_orthogonal_of_degree_lt n p hp]
    simp
  rw [← hcomp]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [f]
  rw [show -(1/2:ℝ)*t+1/2 = (1-t)/2 by ring]
  change (shifted n).eval ((1-t)/2)*t^j =
    (shifted n).eval ((1-t)/2)*p.eval ((1-t)/2)
  unfold p
  simp only [eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  rw [show 1-2*((1-t)/2) = t by ring]

private theorem complexLegendre_power_moment (n j : ℕ) (hj : j < n) :
    (∫ t in (-1:ℝ)..1, complexLegendre n t*(t:ℂ)^j) = 0 := by
  simp_rw [complexLegendre_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [intervalIntegral.integral_ofReal, legendre_power_moment n j hj, Complex.ofReal_zero]

private theorem finite_resolvent_expansion (n : ℕ) {z t : ℂ} (hz : z ≠ 0) (hzt : z - t ≠ 0) :
    (z - t)⁻¹ = (∑ j ∈ Finset.range n, t^j / z^(j + 1)) +
      t^n / (z^n * (z - t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ t, pow_succ z, ih]
    have hn : z^n ≠ 0 := pow_ne_zero _ hz
    field_simp
    ring

private theorem complexLegendreQ_resolvent_tail (n : ℕ) {z : ℂ}
    (hz : z ∈ legendreCutDomain) (h0 : z ≠ 0) :
    complexLegendreQ n z =
      (1/2:ℂ)*∫ t in (-1:ℝ)..1,
        complexLegendre n t*(t:ℂ)^n / (z^n*(z-(t:ℂ))) := by
  let f (t : ℝ) := complexLegendre n t
  have hf : Continuous f := ((legendrePolynomial n).map Complex.ofRealHom).continuous.comp
    Complex.continuous_ofReal
  let r (t : ℝ) := f t*(t:ℂ)^n / (z^n*(z-(t:ℂ)))
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  have hr : IntervalIntegrable r volume (-1:ℝ) 1 :=
    ((hf.mul (Complex.continuous_ofReal.pow n)).continuousOn.div (by fun_prop)
      fun t ht => mul_ne_zero (pow_ne_zero n h0) (sub_ne_zero.mpr (legendreCut_ne_ofReal hz ht)))
      |>.intervalIntegrable_of_Icc hab
  let s (j : ℕ) (t : ℝ) := f t*(t:ℂ)^j / z^(j+1)
  have hs (j : ℕ) : IntervalIntegrable (s j) volume (-1:ℝ) 1 :=
    ((hf.mul (Complex.continuous_ofReal.pow j)).div_const _).intervalIntegrable _ _
  have he (t : ℝ) (ht : t ∈ [[(-1:ℝ), 1]]) :
      f t/(z-(t:ℂ)) = (∑ j ∈ Finset.range n, s j t)+r t := by
    rw [uIcc_of_le hab] at ht
    rw [div_eq_mul_inv, finite_resolvent_expansion n h0
      (sub_ne_zero.mpr (legendreCut_ne_ofReal hz ht)), mul_add, Finset.mul_sum]
    simp only [s, r, mul_div_assoc]
  change (1/2:ℂ)*(∫ t in (-1:ℝ)..1, f t/(z-(t:ℂ))) = (1/2:ℂ)*∫ t in (-1:ℝ)..1, r t
  have hes : IntervalIntegrable (fun t => ∑ j ∈ Finset.range n, s j t) volume (-1:ℝ) 1 := by
    apply Continuous.intervalIntegrable
    unfold s
    fun_prop
  rw [intervalIntegral.integral_congr he,
    intervalIntegral.integral_add hes hr,
    intervalIntegral.integral_finsetSum (fun j _ => hs j)]
  have hzsum : (∑ j ∈ Finset.range n, ∫ t in (-1:ℝ)..1, s j t) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    unfold s
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const,
      show (∫ t in (-1:ℝ)..1, f t*(t:ℂ)^j) = 0 from
        complexLegendre_power_moment n j (Finset.mem_range.mp hj), zero_mul]
  rw [hzsum, zero_add]

private theorem bigNorm_in_cutDomain {z : ℂ} (hz : 2 ≤ ‖z‖) : z ∈ legendreCutDomain := by
  rintro ⟨t,ht,rfl⟩
  rw [Complex.norm_real, Real.norm_eq_abs] at hz
  have ht' := abs_le.mpr ht
  linarith

theorem complexLegendreQ_norm_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 2 ≤ ‖z‖ → ‖complexLegendreQ n z‖ ≤ C/‖z‖^(n+1) := by
  let p (t : ℝ) := complexLegendre n t
  have hp : Continuous p := ((legendrePolynomial n).map Complex.ofRealHom).continuous.comp
    Complex.continuous_ofReal
  obtain ⟨M,hM⟩ := (isCompact_Icc.bddAbove_image hp.norm.continuousOn :
    BddAbove ((fun t : ℝ => ‖p t‖) '' Icc (-1:ℝ) 1))
  let C := max M 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨2*C, by positivity, ?_⟩
  intro z hz
  have hz0 : 0 < ‖z‖ := by linarith
  have hne : z ≠ 0 := norm_pos_iff.mp hz0
  have hb (t : ℝ) (ht : t ∈ uIoc (-1:ℝ) 1) :
      ‖complexLegendre n t*(t:ℂ)^n / (z^n*(z-(t:ℂ)))‖ ≤ (2*C)/‖z‖^(n+1) := by
    rw [uIoc_of_le (by norm_num)] at ht
    have htI : t ∈ Icc (-1:ℝ) 1 := Ioc_subset_Icc_self ht
    have htN : ‖(t:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr htI
    have hpN : ‖complexLegendre n t‖ ≤ C :=
      (hM ⟨t,htI,rfl⟩).trans (le_max_left _ _)
    have hL : ‖z‖/2 ≤ ‖z-(t:ℂ)‖ := by linarith [norm_sub_norm_le z (t:ℂ)]
    have hPos : 0 < ‖z^n*(z-(t:ℂ))‖ := by
      exact norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero n hne)
        (sub_ne_zero.mpr (legendreCut_ne_ofReal (bigNorm_in_cutDomain hz) htI)))
    calc
      ‖complexLegendre n t*(t:ℂ)^n / (z^n*(z-(t:ℂ)))‖ ≤ C/‖z^n*(z-(t:ℂ))‖ := by
        rw [norm_div, norm_mul, norm_pow]
        apply div_le_div_of_nonneg_right _ hPos.le
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) htN) (by positivity)).trans
          (by simpa only [mul_one] using hpN)
      _ ≤ C/(‖z‖^n*(‖z‖/2)) := by
        rw [norm_mul, norm_pow]
        exact div_le_div_of_nonneg_left hC.le (by positivity)
          (mul_le_mul_of_nonneg_left hL (by positivity))
      _ = _ := by rw [pow_succ ‖z‖]; ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [complexLegendreQ_resolvent_tail n (bigNorm_in_cutDomain hz) hne, norm_mul]
  norm_num [Complex.norm_div] at hi ⊢
  linarith

theorem complexLegendreQ_deriv_norm_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 4 ≤ ‖z‖ → ‖deriv (complexLegendreQ n) z‖ ≤ C/‖z‖^(n+2) := by
  obtain ⟨C,hC,h⟩ := complexLegendreQ_norm_bound n
  refine ⟨C*2^(n+2), by positivity, ?_⟩
  intro z hz
  have hz0 : 0 < ‖z‖ := by linarith
  have radiusPos : 0 < ‖z‖/2 := half_pos hz0
  have lower (w : ℂ) (hw : w ∈ Metric.closedBall z (‖z‖/2)) : ‖z‖/2 ≤ ‖w‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    linarith [norm_sub_norm_le z w, norm_sub_rev z w]
  have hD : DifferentiableOn ℂ (complexLegendreQ n) (Metric.closedBall z (‖z‖/2)) :=
    (complexLegendreQ_differentiableOn n).mono (fun w hw => bigNorm_in_cutDomain (by
      linarith [lower w hw]))
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le radiusPos (hD.diffContOnCl_ball subset_rfl)
    (C := C/(‖z‖/2)^(n+1)) (fun w hw => by
      have hw' := lower w (Metric.sphere_subset_closedBall hw)
      exact (h w (by linarith)).trans (div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ radiusPos.le hw' _)))
  calc
    _ ≤ C/(‖z‖/2)^(n+1)/(‖z‖/2) := hc
    _ = _ := by
      rw [div_div, ← pow_succ, div_pow, div_div_eq_mul_div]

end

end PersymmetricExtremals.Chains.SineContinuum
