import PersymmetricExtremals.Chains.GroundState.Convolution
import PersymmetricExtremals.Chains.GroundState.ExponentialPrimitive

namespace PersymmetricExtremals.Chains.GroundState
noncomputable section
open PersymmetricExtremals.Chains.Continuum PersymmetricExtremals.Chains.Sobolev Set MeasureTheory Real
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- The left half `e^{-x} ∫_{t ≤ x} e^t j(t) dt` of the exponential convolution. -/
def leftGreen (j : ℝ → ℝ) (x : ℝ) : ℝ := exp (-x)*∫ t in Iic x, exp t*j t
/-- The right half `e^x ∫_{t > x} e^{-t} j(t) dt` of the exponential convolution. -/
def rightGreen (j : ℝ → ℝ) (x : ℝ) : ℝ := exp x*∫ t in Ioi x, exp (-t)*j t

/-- Integrability on a set: `IntegrableOn (fun t => exp t*j t) (Iic x)`. -/
theorem leftForcing_integrable {j : ℝ → ℝ} (hj : Integrable j) (x : ℝ) :
    IntegrableOn (fun t => exp t*j t) (Iic x) := by
  apply (hj.norm.mul_const (exp x)).integrableOn.mono'
  · exact (continuous_exp.aestronglyMeasurable.mul hj.aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht) (norm_nonneg (j t))

/-- Integrability on a set: `IntegrableOn (fun t => exp (-t)*j t) (Ioi x)`. -/
theorem rightForcing_integrable {j : ℝ → ℝ} (hj : Integrable j) (x : ℝ) :
    IntegrableOn (fun t => exp (-t)*j t) (Ioi x) := by
  apply (hj.norm.mul_const (exp (-x))).integrableOn.mono'
  · exact ((continuous_exp.comp continuous_neg).aestronglyMeasurable.mul hj.aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (neg_le_neg ht.le)) (norm_nonneg (j t))

/-- The identity `packingRep (convolution j) x=leftGreen j x+rightGreen j x`. -/
theorem convolution_halves {j : ℝ → ℝ} (hj : Integrable j) (x : ℝ) :
    packingRep (convolution j) x=leftGreen j x+rightGreen j x := by
  rw [convolution_rep hj,← intervalIntegral.integral_Iic_add_Ioi
    (convolution_kernel_integrable hj x).integrableOn
    (convolution_kernel_integrable hj x).integrableOn (b := x)]
  congr 1
  · rw [leftGreen,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Iic
    intro t ht
    change exp (-|x-t|)*j t=exp (-x)*(exp t*j t)
    rw [abs_of_nonneg (sub_nonneg.mpr (show t ≤ x from ht)),show -(x-t)=-x+t by ring,exp_add]
    ring
  · rw [rightGreen,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change exp (-|x-t|)*j t=exp x*(exp (-t)*j t)
    rw [abs_of_nonpos (sub_nonpos.mpr ht.le),show -(-(x-t))=x+(-t) by ring,exp_add]
    ring

/-- The identity `leftGreen j=exponentialPrimitive (-1) j (∫ t in Iic (0:ℝ), exp t*j t)`. -/
theorem leftGreen_primitive {j : ℝ → ℝ} (hj : Integrable j) :
    leftGreen j=exponentialPrimitive (-1) j (∫ t in Iic (0:ℝ), exp t*j t) := by
  funext x
  have he := intervalIntegral.integral_Iic_sub_Iic (leftForcing_integrable hj 0) (leftForcing_integrable hj x)
  dsimp [leftGreen,exponentialPrimitive]
  simp only [neg_one_mul,neg_neg,one_mul]
  congr 1
  linarith

/-- The identity `rightGreen j=exponentialPrimitive 1 (fun t => -j t) (∫ t in Ioi (0:ℝ), exp
(-t)*j t)`.
-/
theorem rightGreen_primitive {j : ℝ → ℝ} (hj : Integrable j) :
    rightGreen j=exponentialPrimitive 1 (fun t => -j t) (∫ t in Ioi (0:ℝ), exp (-t)*j t) := by
  funext x
  have he := intervalIntegral.integral_Ioi_sub_Ioi' (rightForcing_integrable hj 0) (rightForcing_integrable hj x)
  dsimp [rightGreen,exponentialPrimitive]
  simp only [one_mul,neg_one_mul,mul_neg,intervalIntegral.integral_neg]
  congr 1
  linarith

/-- Absolute continuity on an interval: `AbsolutelyContinuousOnInterval (leftGreen j) a
b`.
-/
theorem leftGreen_locallyAC {j : ℝ → ℝ} (hj : Integrable j) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (leftGreen j) a b := by
  rw [leftGreen_primitive hj]
  exact exponentialPrimitive_locallyAC hj.locallyIntegrable _ _ _ _

/-- Absolute continuity on an interval: `AbsolutelyContinuousOnInterval (rightGreen j) a
b`.
-/
theorem rightGreen_locallyAC {j : ℝ → ℝ} (hj : Integrable j) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (rightGreen j) a b := by
  rw [rightGreen_primitive hj]
  exact exponentialPrimitive_locallyAC hj.neg.locallyIntegrable _ _ _ _

/-- The eventual or almost-everywhere property `∀ᵐ x, HasDerivAt (leftGreen j)
(-leftGreen j x+j x) x`.
-/
theorem leftGreen_derivative_ae {j : ℝ → ℝ} (hj : Integrable j) :
    ∀ᵐ x, HasDerivAt (leftGreen j) (-leftGreen j x+j x) x := by
  rw [leftGreen_primitive hj]
  simpa only [neg_one_mul] using exponentialPrimitive_derivative_ae hj.locallyIntegrable (-1) _

/-- The eventual or almost-everywhere property `∀ᵐ x, HasDerivAt (rightGreen j)
(rightGreen j x-j x) x`.
-/
theorem rightGreen_derivative_ae {j : ℝ → ℝ} (hj : Integrable j) :
    ∀ᵐ x, HasDerivAt (rightGreen j) (rightGreen j x-j x) x := by
  rw [rightGreen_primitive hj]
  simpa only [one_mul,sub_eq_add_neg] using
    exponentialPrimitive_derivative_ae (j := fun t => -j t) hj.neg.locallyIntegrable 1 _

end
end PersymmetricExtremals.Chains.GroundState
