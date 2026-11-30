import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalSummationWeight
import PersymmetricExtremals.Chains.SineContinuum.SpatialProfileIntegrals
import Mathlib.Analysis.Convex.Deriv

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter StringMeasure
open scoped Topology

noncomputable section

theorem spatialNormal_ZOne_second_derivative_neg {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    deriv (deriv spatialZOne) p<0 := by
  let w := spatialWeight p
  have hw : 0<w := bridgeWeight_pos hp
  have hW : w^2=p*(1-p) := sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  have hA : 2*w^2-1<0 := by rw [hW]; nlinarith only [sq_nonneg (p-1/2)]
  have hB : 1/(2*w)-1/(4*w^3)<0 := by
    rw [show 1/(2*w)-1/(4*w^3)=(2*w^2-1)/(4*w^3) by field_simp [hw.ne']; ring]
    exact div_neg_of_neg_of_pos hA (by positivity)
  have hF := spatialNormal_hypergeometric_ge_one hp
  have hF₁ : 0<hypergeometricF p := zero_lt_one.trans_le hF.1
  have hF₂ : 0<hypergeometricF (1-p) := zero_lt_one.trans_le hF.2
  have hD₁ := spatialHypergeometric_derivative_pos hp
  have hD₂ : deriv (fun q => hypergeometricF (1-q)) p<0 := by
    rw [spatialHypergeometric_reflected_derivative hp]
    exact neg_neg_of_pos (spatialHypergeometric_derivative_pos (reflect_mem hp))
  rw [(spatialZOne_second_derivative hp).deriv]
  apply mul_neg_of_pos_of_neg (div_pos pi_pos (by norm_num))
  exact add_neg (mul_neg_of_pos_of_neg (mul_pos hF₁ hF₂) hB)
    (mul_neg_of_pos_of_neg (by change 0<2*w*deriv hypergeometricF p; positivity) hD₂)

/-- The symmetric canonical profile is concave on the parameter interval. -/
theorem spatialNormal_ZOne_concave : ConcaveOn ℝ (Icc (0:ℝ) 1) spatialZOne := by
  refine concaveOn_of_deriv2_nonpos (convex_Icc _ _) spatialZOne_continuousOn ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun _ hp => (spatialZOne_differentiableAt hp).differentiableWithinAt
  · rw [interior_Icc]
    exact fun _ hp => (spatialZOne_second_derivative hp).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro p hp
    exact (spatialNormal_ZOne_second_derivative_neg hp).le

private theorem spatialNormal_ZOne_midpoint_derivative : deriv spatialZOne (1/2)=0 := by
  have hp : (1/2:ℝ)∈Ioo 0 1 := by norm_num
  have h₁ := (spatialZOne_differentiableAt hp).hasDerivAt
  have h₂ := ((spatialZOne_differentiableAt (reflect_mem hp)).hasDerivAt).comp (1/2)
    ((hasDerivAt_id (1/2:ℝ)).const_sub 1)
  rw [show spatialZOne ∘ (fun p : ℝ => 1-p)=spatialZOne from funext spatialZOne_reflect] at h₂
  have h := h₂.unique h₁
  rw [show (1:ℝ)-1/2=1/2 by norm_num,mul_neg_one] at h
  linarith

theorem spatialNormalSummationWeight_derivative_nonneg {p : ℝ} (hp : p∈Ioo (0:ℝ) 1)
    (hHalf : p≤1/2) : 0≤deriv spatialNormalSummationWeight p := by
  have hA : AntitoneOn (deriv spatialZOne) (Ioo (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact fun _ hx => (spatialZOne_second_derivative hx).continuousAt.continuousWithinAt
    · rw [isOpen_Ioo.interior_eq]
      exact fun _ hx => (spatialZOne_second_derivative hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      exact fun _ hx => (spatialNormal_ZOne_second_derivative_neg hx).le
  have hZ : 0≤deriv spatialZOne p := by
    have h := hA hp (by norm_num : (1/2:ℝ)∈Ioo 0 1) hHalf
    rwa [spatialNormal_ZOne_midpoint_derivative] at h
  rw [show spatialNormalSummationWeight=fun p => (16/π^2)*(spatialZOne p)^2 from
    funext spatialNormalSummationWeight_eq_ZOne]
  have h := ((spatialZOne_differentiableAt hp).hasDerivAt.pow 2).const_mul (16/π^2)
  have he : HasDerivAt (fun p => (16/π^2)*(spatialZOne p)^2) _ p := h
  rw [he.deriv]
  have hz := spatialZOne_nonneg hp
  positivity

theorem spatialNormalSummationWeight_continuousOn :
    ContinuousOn spatialNormalSummationWeight (Icc (0:ℝ) 1) := by
  rw [show spatialNormalSummationWeight=fun p => (16/π^2)*(spatialZOne p)^2 from
    funext spatialNormalSummationWeight_eq_ZOne]
  exact (spatialZOne_continuousOn.pow 2).const_mul _

/-- The summation weight increases from the left endpoint to the midpoint. -/
theorem spatialNormalSummationWeight_monotone :
    MonotoneOn spatialNormalSummationWeight (Icc (0:ℝ) (1/2)) := by
  have hsub : Icc (0:ℝ) (1/2)⊆Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (spatialNormalSummationWeight_continuousOn.mono hsub) ?_ ?_
  · rw [interior_Icc]
    exact fun _ hp => (spatialNormalSummationWeight_hasDerivAt ⟨hp.1,hp.2.trans (by norm_num)⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun _ hp => spatialNormalSummationWeight_derivative_nonneg ⟨hp.1,hp.2.trans (by norm_num)⟩ hp.2.le

end
end PersymmetricExtremals.Chains.SineContinuum
