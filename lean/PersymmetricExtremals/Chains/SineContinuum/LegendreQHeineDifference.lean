import PersymmetricExtremals.Chains.SineContinuum.LegendreQAdjacent
import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineDifferentiation

/-! The Heine transform of the difference and the ratio of the squared weights. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real

theorem realLegendreQ_heine_difference (n : ℕ) {u : ℝ} (hu : 0 < u) :
    realLegendreQ n (cosh u)-realLegendreQ (n+1) (cosh u) =
      (cosh u-1)/((n:ℝ)+1)*legendreHeineTransform (legendreHeineDerivativeWeight n) u := by
  let x := cosh u
  have hx : 1 < x := one_lt_cosh.mpr hu.ne'
  have hSum : HasDerivAt (fun y => realLegendreQ n y+realLegendreQ (n+1) y)
      (deriv (realLegendreQ n) x+deriv (realLegendreQ (n+1)) x) x :=
    ((realLegendreQ_hasDerivAt n hx).differentiableAt.hasDerivAt).add
      ((realLegendreQ_hasDerivAt (n+1) hx).differentiableAt.hasDerivAt)
  have h := (realLegendreQ_sum_hasDerivAt_heine n hx).deriv
  rw [hSum.deriv,show arcosh x=u from arcosh_cosh hu.le] at h
  have hr := realLegendreQ_adjacent_derivative n hx
  rw [h] at hr
  have hν : ((n:ℝ)+1) ≠ 0 := by positivity
  calc
    _ = ((x-1)*legendreHeineTransform (legendreHeineDerivativeWeight n) u)/((n:ℝ)+1) := by
      apply (eq_div_iff hν).2
      change (realLegendreQ n x-realLegendreQ (n+1) x)*((n:ℝ)+1) = _
      linear_combination hr
    _ = _ := by change (x-1)*_ / ((n:ℝ)+1) = (x-1)/((n:ℝ)+1)*_; ring

theorem legendreHeineTransform_sumWeight_pos (n : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < legendreHeineTransform (legendreHeineSumWeight n) u := by
  rw [← (realLegendreQ_heine_sum n hu).2]
  exact add_pos (realLegendreQ_cosh_pos n hu) (realLegendreQ_cosh_pos (n+1) hu)

theorem legendreHeineTransform_derivativeWeight_pos (n : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < legendreHeineTransform (legendreHeineDerivativeWeight n) u := by
  have h := sub_pos.mpr (realLegendreQ_cosh_next_lt n hu)
  rw [realLegendreQ_heine_difference n hu] at h
  exact pos_of_mul_pos_right h (div_nonneg (sub_nonneg.mpr (one_le_cosh _)) (by positivity))

theorem axisLegendreD_heine_ratio (n : ℕ) {u : ℝ} (hu : 0 < u) :
    axisLegendreD (n+1) u/axisLegendreD n u =
      (legendreHeineTransform (legendreHeineSumWeight (n+1)) u/
        legendreHeineTransform (legendreHeineSumWeight n) u)*(((n:ℝ)+1)/((n:ℝ)+2))*
      (legendreHeineTransform (legendreHeineDerivativeWeight (n+1)) u/
        legendreHeineTransform (legendreHeineDerivativeWeight n) u) := by
  have hD (k : ℕ) : axisLegendreD k u =
      sinh u*((cosh u-1)/((k:ℝ)+1)*legendreHeineTransform (legendreHeineDerivativeWeight k) u)*
        legendreHeineTransform (legendreHeineSumWeight k) u := by
    rw [axisLegendreD_factor k hu,realLegendreQ_heine_difference k hu,(realLegendreQ_heine_sum k hu).2]
  have hS := (sinh_pos_iff.mpr hu).ne'
  have hX := (sub_pos.mpr (one_lt_cosh.mpr hu.ne')).ne'
  have hG := (legendreHeineTransform_sumWeight_pos n hu).ne'
  have hH := (legendreHeineTransform_derivativeWeight_pos n hu).ne'
  have hν₁ : ((n:ℝ)+1) ≠ 0 := by positivity
  have hν₂ : ((n:ℝ)+2) ≠ 0 := by positivity
  have hSucc : ((n+1:ℕ):ℝ)+1 = (n:ℝ)+2 := by push_cast; ring
  rw [hD (n+1),hD n,hSucc]
  field_simp [hS,hX,hG,hH,hν₁,hν₂]

end

end PersymmetricExtremals.Chains.SineContinuum
