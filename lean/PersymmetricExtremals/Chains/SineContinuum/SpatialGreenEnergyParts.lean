import PersymmetricExtremals.Chains.SineContinuum.SpatialGreenODE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory Filter
open scoped Interval Topology

noncomputable section

/-- The boundary term in the weighted Green integration by parts. -/
def spatialGreenBoundary (s p : ℝ) : ℝ :=
  spatialZOne p*spatialDirichletGreen s p*deriv (spatialDirichletGreen s) p-
    (deriv spatialZOne p/2)*(spatialDirichletGreen s p)^2

/-- The lower-order coefficient in the weighted Green identity. -/
def spatialGreenCorrection (p : ℝ) : ℝ :=
  (1/2)*deriv (deriv spatialZOne) p-(1/4)*spatialZOne p/spatialWeight p^2

theorem spatialGreenCorrection_formula {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    spatialGreenCorrection p = -spatialZOne p/(8*spatialWeight p^4)-
      (π/4)*spatialWeight p*deriv hypergeometricF p*deriv hypergeometricF (1-p) :=
  (spatialZOne_weighted_concavity hp).1

theorem spatialGreenCorrection_neg {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) : spatialGreenCorrection p<0 := by
  rw [spatialGreenCorrection_formula hp]
  exact (spatialZOne_weighted_concavity hp).2

theorem spatialWeight_derivative_formula {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt spatialWeight ((1-2*p)/(2*spatialWeight p)) p := by
  have h : HasDerivAt (fun q : ℝ => q*(1-q)) (1-2*p) p := by
    convert (hasDerivAt_id p).mul ((hasDerivAt_id p).const_sub 1) using 1
    · rfl
    · simp only [id,one_mul]
      ring
  have hD := (hasDerivAt_sqrt (mul_pos hp.1 (sub_pos.mpr hp.2)).ne').comp p h
  convert hD using 1
  · rfl
  · unfold spatialWeight
    ring

theorem spatialZOne_differentiableAt {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ spatialZOne p := by
  have hW := (spatialWeight_derivative_formula hp).differentiableAt
  have hF := (regularSolution.hasDerivAt_value p hp).differentiableAt
  have hR := ((regularSolution.hasDerivAt_value (1-p) (reflect_mem hp)).comp p
    ((hasDerivAt_id p).const_sub 1)).differentiableAt
  exact ((hW.const_mul (π/4)).mul hF).mul hR

theorem spatialDirichletGreen_differentiableAt {s p : ℝ} (hs : s∈Ioo (0:ℝ) 1)
    (hp : p∈Ioo (0:ℝ) 1) (hne : p≠s) : DifferentiableAt ℝ (spatialDirichletGreen s) p := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact (spatialDirichletGreen_hasDerivAt_left ⟨hp.1,h⟩ hs).differentiableAt
  · exact (spatialDirichletGreen_hasDerivAt_right ⟨h,hp.2⟩ hs).differentiableAt

theorem spatialGreenBoundary_hasDerivAt {s p : ℝ} (hs : s∈Ioo (0:ℝ) 1)
    (hp : p∈Ioo (0:ℝ) 1) (hne : p≠s) :
    HasDerivAt (spatialGreenBoundary s)
      (spatialZOne p*(deriv (spatialDirichletGreen s) p)^2-
        spatialGreenCorrection p*(spatialDirichletGreen s p)^2) p := by
  have hZ := (spatialZOne_differentiableAt hp).hasDerivAt
  have hG := (spatialDirichletGreen_differentiableAt hs hp hne).hasDerivAt
  have hG₂ := spatialDirichletGreen_second hs hp hne
  have hZ₂ : HasDerivAt (deriv spatialZOne) (deriv (deriv spatialZOne) p) p :=
    (spatialZOne_second_derivative hp).congr_deriv (spatialZOne_second_derivative hp).deriv.symm
  have h := ((hZ.mul hG).mul hG₂).sub ((hZ₂.div_const 2).mul (hG.pow 2))
  convert h using 1
  · rfl
  · simp only [spatialGreenCorrection,Pi.mul_apply,Pi.pow_apply]
    ring

theorem spatialZOne_weighted_first {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    spatialWeight p^2*deriv spatialZOne p =
      ((1-2*p)/2)*spatialZOne p+(π/4)*spatialWeight p*
        (spatialDirichletLeft p*hypergeometricF (1-p)-hypergeometricF p*spatialDirichletLeft (1-p)) := by
  have hw : 0<spatialWeight p := sqrt_pos.mpr (mul_pos hp.1 (sub_pos.mpr hp.2))
  have hs : spatialWeight p^2=p*(1-p) := sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  have hW := spatialWeight_derivative_formula hp
  have hF := regularSolution.hasDerivAt_value p hp
  have hR := ((regularSolution.hasDerivAt_value (1-p) (reflect_mem hp)).comp p
    ((hasDerivAt_id p).const_sub 1))
  have hD := (((hW.const_mul (π/4)).mul hF).mul hR).deriv
  change deriv spatialZOne p = _ at hD
  rw [hD]
  change spatialWeight p^2*((π/4*((1-2*p)/(2*spatialWeight p))*hypergeometricF p+
    π/4*spatialWeight p*regularSolution.firstDerivative p)*hypergeometricF (1-p)+
    (π/4*spatialWeight p*hypergeometricF p)*(regularSolution.firstDerivative (1-p)*(-1))) = _
  unfold spatialZOne spatialDirichletLeft
  rw [sub_sub_cancel,mul_comm (1-p) p,← hs]
  field_simp [hw.ne']
  ring

theorem spatialZOne_weighted_first_bound {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    |spatialWeight p^2*deriv spatialZOne p| ≤ spatialZOne p/2+spatialWeight p/4 := by
  have hw : 0≤spatialWeight p := sqrt_nonneg _
  have hF := hypergeometricF_pos (Ioo_subset_Ico_self hp)
  have hR := hypergeometricF_pos (Ioo_subset_Ico_self (reflect_mem hp))
  have hA := spatialDirichletLeft_pos hp
  have hB := spatialDirichletLeft_pos (reflect_mem hp)
  have hZ : 0≤spatialZOne p := by unfold spatialZOne; positivity
  have hdiff : |spatialDirichletLeft p*hypergeometricF (1-p)-
      hypergeometricF p*spatialDirichletLeft (1-p)| ≤ 1/π := by
    rw [abs_le]
    have h := spatialDirichletLeft_wronskian hp
    constructor <;> linarith [mul_nonneg hF.le hB.le,mul_nonneg hA.le hR.le]
  have hlin : |1-2*p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hp.1,hp.2]
  rw [spatialZOne_weighted_first hp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (π/4*spatialWeight p),abs_of_nonneg hZ,
    abs_of_nonneg (show 0≤π/4*spatialWeight p by positivity),abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have h₁ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlin (by norm_num : (0:ℝ)≤2)) hZ
  have h₂ := mul_le_mul_of_nonneg_left hdiff (show 0≤π/4*spatialWeight p by positivity)
  have hπ : (π/4*spatialWeight p)*(1/π)=spatialWeight p/4 := by field_simp [pi_ne_zero]
  rw [hπ] at h₂
  linarith

end
end PersymmetricExtremals.Chains.SineContinuum
