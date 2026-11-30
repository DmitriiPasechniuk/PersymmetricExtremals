import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineComparison
import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineDifference
import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineWeightConvexity

/-! Strict decrease of the consecutive Legendre ratios and sign regularity. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set

private theorem legendreHeineG_continuousOn (n : ℕ) : ContinuousOn (legendreHeineG n) (Ioi 0) := by
  unfold legendreHeineG
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro t ht
  exact (sinh_pos_iff.mpr (half_pos ht)).ne'

private theorem legendreHeineSumWeight_continuousOn (n : ℕ) :
    ContinuousOn (legendreHeineSumWeight n) (Ioi 0) :=
  (legendreHeineG_continuousOn n).mul (by fun_prop)

private theorem legendreHeineDerivativeWeight_continuousOn (n : ℕ) :
    ContinuousOn (legendreHeineDerivativeWeight n) (Ioi 0) := by
  have h : ContinuousOn (fun t => heineCoth (t/2)/2) (Ioi 0) := by
    intro t ht
    have hd := ((heineCoth_hasDerivAt (half_pos ht)).comp t ((hasDerivAt_id t).div_const 2)).div_const 2
    exact hd.continuousAt.continuousWithinAt
  have hC : ContinuousOn (fun _ : ℝ => (n:ℝ)+1) (Ioi 0) := continuousOn_const
  exact ((hC.add h).mul (legendreHeineG_continuousOn n)).congr
    (fun t ht => legendreHeineDerivativeWeight_eq_coth n ht)

theorem legendreHeineTransform_sumWeight_ratio_strictAnti (n : ℕ) :
    StrictAntiOn (fun u => legendreHeineTransform (legendreHeineSumWeight (n+1)) u /
      legendreHeineTransform (legendreHeineSumWeight n) u) (Ioi 0) :=
  legendreHeineTransform_ratio_strictAnti
    (fun _ hs => legendreHeineSumWeight_pos n hs) (fun _ hs => legendreHeineSumWeight_pos (n+1) hs)
    (legendreHeineSumWeight_continuousOn n) (legendreHeineSumWeight_continuousOn (n+1))
    (fun _ hu => (realLegendreQ_heine_sum n hu).1) (fun _ hu => (realLegendreQ_heine_sum (n+1) hu).1)
    (legendreHeineSumWeight_log_convexOn n) (legendreHeineSumWeight_ratio_strictAnti n)

theorem legendreHeineTransform_derivativeWeight_ratio_strictAnti (n : ℕ) :
    StrictAntiOn (fun u => legendreHeineTransform (legendreHeineDerivativeWeight (n+1)) u /
      legendreHeineTransform (legendreHeineDerivativeWeight n) u) (Ioi 0) :=
  legendreHeineTransform_ratio_strictAnti
    (fun _ hs => legendreHeineDerivativeWeight_pos n hs) (fun _ hs => legendreHeineDerivativeWeight_pos (n+1) hs)
    (legendreHeineDerivativeWeight_continuousOn n) (legendreHeineDerivativeWeight_continuousOn (n+1))
    (fun _ hu => legendreHeineDerivativeWeight_integrable n hu)
    (fun _ hu => legendreHeineDerivativeWeight_integrable (n+1) hu)
    (legendreHeineDerivativeWeight_log_convexOn n) (legendreHeineDerivativeWeight_ratio_strictAnti n)

theorem axisLegendreD_ratio_strictAnti (n : ℕ) :
    StrictAntiOn (fun u => axisLegendreD (n+1) u/axisLegendreD n u) (Ioi 0) := by
  intro u hu v hv huv
  dsimp only
  rw [axisLegendreD_heine_ratio n hu,axisLegendreD_heine_ratio n hv]
  have hc : 0 < ((n:ℝ)+1)/((n:ℝ)+2) := by positivity
  apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
  · exact mul_le_mul_of_nonneg_right (legendreHeineTransform_sumWeight_ratio_strictAnti n hu hv huv).le hc.le
  · exact legendreHeineTransform_derivativeWeight_ratio_strictAnti n hu hv huv
  · exact (div_pos (legendreHeineTransform_derivativeWeight_pos (n+1) hv)
      (legendreHeineTransform_derivativeWeight_pos n hv)).le
  · exact mul_pos (div_pos (legendreHeineTransform_sumWeight_pos (n+1) hu)
      (legendreHeineTransform_sumWeight_pos n hu)) hc

theorem axisLegendreD_minor_neg {n m : ℕ} (hnm : n < m) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    axisLegendreD n u*axisLegendreD m v-axisLegendreD n v*axisLegendreD m u < 0 := by
  have hv := hu.trans huv
  have hU (k : ℕ) := axisLegendreD_pos k hu
  have hV (k : ℕ) := axisLegendreD_pos k hv
  have h : StrictAnti (fun k => axisLegendreD k v/axisLegendreD k u) := by
    apply strictAnti_nat_of_succ_lt
    intro k
    have hCross := (div_lt_div_iff₀ (hV k) (hU k)).1 (axisLegendreD_ratio_strictAnti k hu hv huv)
    exact (div_lt_div_iff₀ (hU (k+1)) (hU k)).2 (by simpa only [mul_comm] using hCross)
  have hCross := (div_lt_div_iff₀ (hU m) (hU n)).1 (h hnm)
  exact sub_neg.mpr (by simpa only [mul_comm] using hCross)

end

end PersymmetricExtremals.Chains.SineContinuum
