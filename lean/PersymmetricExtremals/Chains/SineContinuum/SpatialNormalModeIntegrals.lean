import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalModeBound
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalSquareIntegrals

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

theorem spatialNormal_mode_input_continuousOn (j : ℕ) :
    ContinuousOn (spatialNormalModeInput j) (Ioo (0:ℝ) 1) := by
  have hL : ContinuousOn (legendreValue j) (Ioo (0:ℝ) 1) := (shifted j).continuous.continuousOn
  have hL' := (spatialNormal_continuous_legendre_deriv j).continuousOn (s := Ioo (0:ℝ) 1)
  have hF : ContinuousOn hypergeometricF (Ioo (0:ℝ) 1) :=
    fun _ hp => (spatialNormalF₁_hasDerivAt hp).continuousAt.continuousWithinAt
  have hG : ContinuousOn spatialNormalF₂ (Ioo (0:ℝ) 1) :=
    fun _ hp => (spatialNormalF₂_hasDerivAt hp).continuousAt.continuousWithinAt
  have hF' : ContinuousOn (deriv hypergeometricF) (Ioo (0:ℝ) 1) :=
    fun _ hp => (spatialHypergeometric_second_derivatives hp).1.continuousAt.continuousWithinAt
  have hG' : ContinuousOn (deriv spatialNormalF₂) (Ioo (0:ℝ) 1) :=
    fun _ hp => (spatialHypergeometric_second_derivatives hp).2.continuousAt.continuousWithinAt
  have hW₁ : ContinuousOn (spatialNormalWronskian hypergeometricF j) (Ioo (0:ℝ) 1) :=
    (hF.mul hL').sub (hF'.mul hL)
  have hW₂ : ContinuousOn (spatialNormalWronskian spatialNormalF₂ j) (Ioo (0:ℝ) 1) :=
    (hG.mul hL').sub (hG'.mul hL)
  have hw : ContinuousOn spatialWeight (Ioo (0:ℝ) 1) :=
    fun _ hp => (spatialWeight_derivative_formula hp).continuousAt.continuousWithinAt
  have hP (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) : hypergeometricF p*spatialNormalF₂ p≠0 := by
    have h := spatialNormal_hypergeometric_ge_one hp
    exact mul_ne_zero (by linarith [h.1]) (by linarith [h.2])
  exact (((hL.pow 2).const_mul _).div (hF.mul hG) hP).sub
    ((((hw.pow 2).mul hW₁).mul hW₂).div ((hF.mul hG).pow 2) fun p hp => pow_ne_zero _ (hP p hp))

private theorem spatialNormal_mode_weighted_integrable (j : ℕ) (F : ℝ → ℝ)
    (hF : ContinuousOn F (Ioo (0:ℝ) 1)) (hI : IntegrableOn (fun p => (F p)^2) (Ioo (0:ℝ) 1) volume) :
    IntegrableOn (fun p => spatialNormalModeInput j p*(F p)^2) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨C,hC⟩ := spatialNormal_mode_input_bound j
  refine (hI.const_mul C).mono' (((spatialNormal_mode_input_continuousOn j).mul (hF.pow 2)).aestronglyMeasurable
    measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  change ‖spatialNormalModeInput j p*(F p)^2‖≤C*(F p)^2
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg (F p))]
  exact mul_le_mul_of_nonneg_right (hC p hp) (sq_nonneg _)

/-- Integrating each of the two normal primitives gives the exact integral formula for `M g_j`. -/
theorem spatialNormal_mode_integrated (j : ℕ) {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    let F₁ := hypergeometricF
    let F₂ := spatialNormalF₂
    let L := legendreValue j
    let W₁ := spatialNormalWronskian F₁ j
    let W₂ := spatialNormalWronskian F₂ j
    let g := spatialNormalModeInput j
    IntegrableOn (fun p => g p*(F₁ p)^2) (Ioo (0:ℝ) s) volume ∧
    IntegrableOn (fun p => g p*(F₂ p)^2) (Ioo s 1) volume ∧
    (∫ p in Ioo (0:ℝ) s, g p*(F₁ p)^2) = -spatialWeight s^2*L s*W₁ s/F₂ s ∧
    (∫ p in Ioo s 1, g p*(F₂ p)^2) = spatialWeight s^2*L s*W₂ s/F₁ s ∧
    spatialNormalModeOperator g s = spatialWeight s^2*L s*
      ((deriv F₁ s)^2*F₂ s*W₂ s-(deriv F₂ s)^2*F₁ s*W₁ s)/(F₁ s*F₂ s) := by
  dsimp only
  let F₁ := hypergeometricF
  let F₂ := spatialNormalF₂
  let L := legendreValue j
  let W₁ := spatialNormalWronskian F₁ j
  let W₂ := spatialNormalWronskian F₂ j
  let g := spatialNormalModeInput j
  let U (p : ℝ) := spatialWeight p^2*L p*W₁ p/F₂ p
  let V (p : ℝ) := spatialWeight p^2*L p*W₂ p/F₁ p
  have hC₁ : ContinuousOn F₁ (Ioo (0:ℝ) 1) :=
    fun _ hp => (spatialNormalF₁_hasDerivAt hp).continuousAt.continuousWithinAt
  have hC₂ : ContinuousOn F₂ (Ioo (0:ℝ) 1) :=
    fun _ hp => (spatialNormalF₂_hasDerivAt hp).continuousAt.continuousWithinAt
  have hI := spatialNormal_F_square_integrable
  have hL : IntegrableOn (fun p => g p*(F₁ p)^2) (Ioo (0:ℝ) s) volume :=
    (spatialNormal_mode_weighted_integrable j F₁ hC₁ hI.1).mono_set (Ioo_subset_Ioo_right hs.2.le)
  have hR : IntegrableOn (fun p => g p*(F₂ p)^2) (Ioo s 1) volume :=
    (spatialNormal_mode_weighted_integrable j F₂ hC₂ hI.2).mono_set (Ioo_subset_Ioo_left hs.1.le)
  have hIL : IntervalIntegrable (fun p => -g p*(F₁ p)^2) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le,integrableOn_Ioc_iff_integrableOn_Ioo]
    refine hL.neg.congr (ae_of_all _ fun p => ?_)
    change -(g p*(F₁ p)^2)=-g p*(F₁ p)^2
    rw [neg_mul]
  have hIR : IntervalIntegrable (fun p => -g p*(F₂ p)^2) volume s 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le,integrableOn_Ioc_iff_integrableOn_Ioo]
    refine hR.neg.congr (ae_of_all _ fun p => ?_)
    change -(g p*(F₂ p)^2)=-g p*(F₂ p)^2
    rw [neg_mul]
  have hD (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) : HasDerivAt U (-g p*(F₁ p)^2) p ∧
      HasDerivAt V (-g p*(F₂ p)^2) p := by
    have h := spatialNormal_mode_primitive_derivatives j hp
    exact ⟨h.1,h.2.1⟩
  have hB := spatialNormal_mode_primitive_limits j
  have hLeft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs.1
    (fun p hp => (hD p ⟨hp.1,hp.2.trans hs.2⟩).1) hIL hB.1
    ((hD s hs).1.continuousAt.continuousWithinAt (s := Iio s)).tendsto
  have hRight := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs.2
    (fun p hp => (hD p ⟨hs.1.trans hp.1,hp.2⟩).2) hIR
    ((hD s hs).2.continuousAt.continuousWithinAt (s := Ioi s)).tendsto hB.2.1
  simp only [neg_mul,integral_neg,intervalIntegral.integral_of_le hs.1.le,
    integral_Ioc_eq_integral_Ioo,sub_zero] at hLeft
  simp only [neg_mul,integral_neg,intervalIntegral.integral_of_le hs.2.le,
    integral_Ioc_eq_integral_Ioo,zero_sub] at hRight
  have hEL : (∫ p in Ioo (0:ℝ) s, g p*(F₁ p)^2)=-U s := neg_eq_iff_eq_neg.mp hLeft
  have hER : (∫ p in Ioo s 1, g p*(F₂ p)^2)=V s := neg_injective hRight
  refine ⟨hL,hR,?_,hER,?_⟩
  · rw [hEL]
    unfold U L W₁ F₁ F₂
    ring
  · change spatialNormalModeOperator g s=spatialWeight s^2*L s*
      ((deriv F₁ s)^2*F₂ s*W₂ s-(deriv F₂ s)^2*F₁ s*W₁ s)/(F₁ s*F₂ s)
    unfold spatialNormalModeOperator
    change (deriv F₁ s)^2*(∫ p in Ioo s 1, g p*(F₂ p)^2)+
      (deriv F₂ s)^2*(∫ p in Ioo (0:ℝ) s, g p*(F₁ p)^2)=_
    rw [hEL,hER]
    have hF := spatialNormal_hypergeometric_ge_one hs
    have h₁ : F₁ s≠0 := by linarith [hF.1]
    have h₂ : F₂ s≠0 := by linarith [hF.2]
    unfold U V
    field_simp [h₁,h₂]
    ring

/-- The exact mode identity of display (5.3). -/
theorem spatialNormal_mode_identity (j : ℕ) {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    π*spatialNormalModeOperator (spatialNormalModeInput j) s =
      (deriv (legendreValue j) s)^2-
        spatialNormalWronskian hypergeometricF j s*spatialNormalWronskian spatialNormalF₂ j s/
          (hypergeometricF s*spatialNormalF₂ s) := by
  let F₁ := hypergeometricF
  let F₂ := spatialNormalF₂
  let L := legendreValue j
  let W₁ := spatialNormalWronskian F₁ j
  let W₂ := spatialNormalWronskian F₂ j
  let D := deriv (fun q => F₁ q*F₂ q)
  have hI := (spatialNormal_mode_integrated j hs).2.2.2.2
  have hA := spatialNormal_mode_algebra j hs
  dsimp only at hI hA
  rw [hI,hA]
  have hW := spatialNormal_wronskian hs
  have hC : π*spatialWeight s^2*(deriv F₁ s*F₂ s-F₁ s*deriv F₂ s)=1 := by
    have hh : π*(1/π)=1 := mul_one_div_cancel pi_ne_zero
    linear_combination π*hW+hh
  have hF := spatialNormal_hypergeometric_ge_one hs
  have h₁ : hypergeometricF s≠0 := by linarith [hF.1]
  have h₂ : spatialNormalF₂ s≠0 := by linarith [hF.2]
  calc
    _ = (π*spatialWeight s^2*(deriv F₁ s*F₂ s-F₁ s*deriv F₂ s))*
        (L s*(deriv L s*D s-L s*deriv F₁ s*deriv F₂ s)/(F₁ s*F₂ s)) := by
      dsimp only [F₁,F₂,L,D]
      ring
    _ = L s*(deriv L s*D s-L s*deriv F₁ s*deriv F₂ s)/(F₁ s*F₂ s) := by rw [hC,one_mul]
    _ = _ := by
      have hF₁ := spatialNormalF₁_hasDerivAt hs
      have hF₂ := spatialNormalF₂_hasDerivAt hs
      have hP : HasDerivAt (fun q => hypergeometricF q*spatialNormalF₂ q) _ s := hF₁.mul hF₂
      dsimp only [D,F₁,F₂,L,W₁,W₂]
      rw [hP.deriv]
      unfold spatialNormalWronskian
      rw [hF₁.deriv,hF₂.deriv]
      field_simp [h₁,h₂]
      ring

end
end PersymmetricExtremals.Chains.SineContinuum
