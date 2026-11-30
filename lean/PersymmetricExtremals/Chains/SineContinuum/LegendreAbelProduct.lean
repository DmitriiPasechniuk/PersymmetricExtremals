import PersymmetricExtremals.Chains.SineContinuum.LegendreSquareEquation
import PersymmetricExtremals.Chains.SineContinuum.LegendrePolynomialBasis
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The arcsine change of variable and the equal-angle Legendre product formula. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Polynomial Real Set MeasureTheory
open scoped Interval

/-- The Abel transform in the variable `v = sin θ ^ 2`. -/
def profileAbelTransform (u : ℝ → ℝ) (v : ℝ) : ℝ :=
  (1/π) * ∫ s in Ioo 0 v, u s / sqrt (s*(v-s))

private theorem arcsine_chart {v : ℝ} (hv : 0 < v) (u : ℝ → ℝ) (hu : Continuous u) :
    IntegrableOn (fun s => u s / sqrt (s*(v-s))) (Ioo 0 v) ∧
    profileAbelTransform u v = (2/π) * ∫ t in (0 : ℝ)..π/2, u (v*sin t^2) := by
  let g (t : ℝ) := v*sin t^2
  let dg (t : ℝ) := 2*v*sin t*cos t
  let f (s : ℝ) := u s / sqrt (s*(v-s))
  have hhalf : 0 < π/2 := half_pos pi_pos
  have hg : Continuous g := by unfold g; fun_prop
  have hdg (t : ℝ) : HasDerivAt g (dg t) t := by
    convert ((hasDerivAt_sin t).pow 2).const_mul v using 1
    norm_num [dg]
    ring
  have hstrict : StrictMonoOn g (Icc 0 (π/2)) := by
    intro t ht w hw htw
    have ht' : t ∈ Icc (-(π/2)) (π/2) := ⟨(neg_nonpos.mpr hhalf.le).trans ht.1, ht.2⟩
    have hw' : w ∈ Icc (-(π/2)) (π/2) := ⟨(neg_nonpos.mpr hhalf.le).trans hw.1, hw.2⟩
    have hst := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [pi_pos]))
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (strictMonoOn_sin ht' hw' htw) hst (by decide : (2:ℕ) ≠ 0)) hv
  have himage : g '' Ioo 0 (π/2) = Ioo 0 v := by
    rw [hg.continuousOn.image_Ioo_of_strictMonoOn hhalf.le hstrict]
    simp [g]
  have hd (t : ℝ) (ht : t ∈ Ioo 0 (π/2)) :
      HasDerivWithinAt g (dg t) (Ioo 0 (π/2)) t := (hdg t).hasDerivWithinAt
  have hm := (hstrict.mono Ioo_subset_Icc_self).monotoneOn
  have heq : EqOn (fun t => dg t • f (g t)) (fun t => 2*u (g t)) (Ioo 0 (π/2)) := by
    intro t ht
    have hs := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [pi_pos]))
    have hc := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [ht.1],ht.2⟩)
    have hvsc : 0 < v*sin t*cos t := by positivity
    have hgc : v-g t = v*cos t^2 := by
      dsimp [g]
      linear_combination -v*sin_sq_add_cos_sq t
    have hroot : sqrt (g t*(v-g t)) = v*sin t*cos t := by
      rw [hgc, show g t*(v*cos t^2) = (v*sin t*cos t)^2 by dsimp [g]; ring, sqrt_sq hvsc.le]
    simp only [f, hroot, smul_eq_mul, dg]
    field_simp [hv.ne', hs.ne', hc.ne']
  have hint := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo hd hm f
  have hI : IntegrableOn (fun t => 2*u (g t)) (Ioo 0 (π/2)) :=
    ((continuous_const.mul (hu.comp hg)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [himage, integrableOn_congr_fun heq measurableSet_Ioo] at hint
  refine ⟨hint.mpr hI, ?_⟩
  have hi := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hd hm f
  rw [himage, setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul] at hi
  have hconvert : (∫ t in Ioo 0 (π/2), u (g t)) = ∫ t in (0:ℝ)..π/2, u (g t) := by
    rw [intervalIntegral.integral_of_le hhalf.le, integral_Ioc_eq_integral_Ioo]
  change (1/π)*(∫ s in Ioo 0 v, f s) = _
  rw [hi, hconvert]
  ring

private def arcsineMoment (k : ℕ) : ℝ :=
  (2/π) * ∫ t in (0 : ℝ)..π/2, sin t^(2*k)

private theorem arcsineMoment_zero : arcsineMoment 0 = 1 := by
  simp [arcsineMoment, intervalIntegral.integral_const, smul_eq_mul]

private theorem arcsineMoment_recurrence (k : ℕ) :
    ((k:ℝ)+1)*arcsineMoment (k+1) = ((k:ℝ)+1/2)*arcsineMoment k := by
  have h := integral_sin_pow (a := (0 : ℝ)) (b := π/2) (2*k)
  unfold arcsineMoment
  rw [show 2*(k+1)=2*k+2 by omega, h]
  simp [sin_pi_div_two, cos_pi_div_two]
  field_simp [pi_ne_zero]

private def arcsineLegendrePolynomial (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range ((shifted n).natDegree+1),
    monomial j ((shifted n).coeff j * arcsineMoment j)

private theorem arcsineLegendrePolynomial_coeff (n j : ℕ) :
    (arcsineLegendrePolynomial n).coeff j = (shifted n).coeff j*arcsineMoment j := by
  rw [arcsineLegendrePolynomial, finsetSum_coeff]
  by_cases hj : j ∈ Finset.range ((shifted n).natDegree+1)
  · rw [Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro i _ hne
      simp [coeff_monomial, hne]
  · have hz : (shifted n).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hj)
    rw [hz, zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i ≠ j := by rintro rfl; exact hj hi
    simp [coeff_monomial, hne]

private theorem arcsineLegendrePolynomial_square (n : ℕ) :
    (arcsineLegendrePolynomial n).comp (C 4*(X-X^2)) = (shifted n)^2 := by
  apply legendre_square_of_recurrence
  · simp [arcsineLegendrePolynomial_coeff, shifted_coeff, arcsineMoment_zero]
  · intro k
    simp only [arcsineLegendrePolynomial_coeff]
    linear_combination ((k:ℝ)+1)^2*(shifted n).coeff (k+1)*arcsineMoment_recurrence k +
      ((k:ℝ)+1/2)*arcsineMoment k*shifted_coeff_recurrence n k

private theorem arcsineLegendrePolynomial_eval (n : ℕ) (v : ℝ) :
    (arcsineLegendrePolynomial n).eval v =
      (2/π)*∫ t in (0 : ℝ)..π/2, (shifted n).eval (v*sin t^2) := by
  have hs (t : ℝ) :
      (shifted n).eval (v*sin t^2) =
        ∑ j ∈ Finset.range ((shifted n).natDegree+1),
          ((shifted n).coeff j*v^j)*sin t^(2*j) := by
    have he := congrArg (fun p : Polynomial ℝ => p.eval (v*sin t^2)) (as_sum_range (shifted n))
    rw [eval_finsetSum] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_monomial, mul_pow, ← pow_mul]
    ring
  simp_rw [hs]
  rw [intervalIntegral.integral_finsetSum
    (f := fun j t => ((shifted n).coeff j*v^j)*sin t^(2*j)) (fun j _ => by
      apply Continuous.intervalIntegrable
      fun_prop),
    Finset.mul_sum, arcsineLegendrePolynomial, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_monomial, intervalIntegral.integral_const_mul, arcsineMoment]
  ring

theorem profileAbel_legendre {n : ℕ} {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    IntegrableOn (fun s => legendre n (1-2*s) / sqrt (s*(sin θ^2-s))) (Ioo 0 (sin θ^2)) ∧
    profileAbelTransform (fun s => legendre n (1-2*s)) (sin θ^2) = legendre n (cos θ)^2 := by
  have hsin := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hs (s : ℝ) : legendre n (1-2*s) = (shifted n).eval s := by
    unfold legendre
    rw [show (1-(1-2*s))/2=s by ring]
  simp_rw [hs]
  have hc := arcsine_chart (sq_pos_of_pos hsin) ((shifted n).eval) (shifted n).continuous
  refine ⟨hc.1, ?_⟩
  rw [hc.2, ← arcsineLegendrePolynomial_eval]
  let p := (1-cos θ)/2
  have hsp : sin θ^2 = 4*(p-p^2) := by
    dsimp [p]
    linear_combination sin_sq_add_cos_sq θ
  have he := congrArg (fun q : Polynomial ℝ => q.eval p) (arcsineLegendrePolynomial_square n)
  simp only [eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_pow] at he
  rw [← hsp] at he
  exact he

theorem legendre_product_argument (θ φ : ℝ) :
    cos θ^2+sin θ^2*cos φ = 1-2*(sin θ^2*sin (φ/2)^2) := by
  rw [show cos φ = 1-2*sin (φ/2)^2 by
    conv_lhs => rw [show φ = φ/2+φ/2 by ring, cos_add]
    linear_combination sin_sq_add_cos_sq (φ/2)]
  linear_combination sin_sq_add_cos_sq θ

/-- The equal-angle product identity written as an integral in the angle. -/
theorem legendre_product_formula {n : ℕ} {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    (1/π)*(∫ φ in (0 : ℝ)..π, legendre n (cos θ^2+sin θ^2*cos φ)) = legendre n (cos θ)^2 := by
  simp_rw [legendre_product_argument]
  rw [intervalIntegral.integral_comp_div (fun x => legendre n (1-2*(sin θ^2*sin x^2)))
    (by norm_num : (2 : ℝ) ≠ 0)]
  rw [zero_div, smul_eq_mul, ← mul_assoc, show (1/π)*(2:ℝ) = 2/π by ring]
  have hu : Continuous (fun s : ℝ => legendre n (1-2*s)) := by
    unfold legendre
    exact (shifted n).continuous.comp (by fun_prop)
  have hv := sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  exact (arcsine_chart hv _ hu).2.symm.trans (profileAbel_legendre hθ).2

end

end PersymmetricExtremals.Chains.SineContinuum
