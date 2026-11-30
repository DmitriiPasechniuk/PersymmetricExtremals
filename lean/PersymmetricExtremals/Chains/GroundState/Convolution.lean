import PersymmetricExtremals.Chains.Sobolev.PackingSpace

namespace PersymmetricExtremals.Chains.GroundState
noncomputable section
open PersymmetricExtremals.Chains.Continuum PersymmetricExtremals.Chains.Sobolev Set MeasureTheory Real
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- Integrability: `Integrable (fun x => j x • feature x)`. -/
theorem synthesisL1_integrable {j : ℝ → ℝ} (hj : Integrable j) :
    Integrable (fun x => j x • feature x) := by
  apply hj.norm.mono'
  · exact hj.aestronglyMeasurable.smul feature_continuous.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x => by simp [norm_smul,feature_norm])

/-- The exponential convolution, as an H1 element for arbitrary L1 data. -/
def convolution (j : ℝ → ℝ) : H1 := ∫ x, j x • feature x

/-- The exponential convolution in the Sobolev normalization of Section 2.1. -/
theorem convolution_rep {j : ℝ → ℝ} (hj : Integrable j) (x : ℝ) :
    packingRep (convolution j) x = ∫ y, exp (-|x-y|)*j y := by
  rw [← packing_reproducing, convolution, ← integral_inner (synthesisL1_integrable hj) (feature x)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    change inner ℝ (feature x) (j y • feature y) = exp (-|x-y|)*j y
    rw [real_inner_smul_right,feature_inner,mul_comm])

/-- Integrability: `Integrable (fun y => exp (-|x-y|)*j y)`. -/
theorem convolution_kernel_integrable {j : ℝ → ℝ} (hj : Integrable j) (x : ℝ) :
    Integrable (fun y => exp (-|x-y|)*j y) := by
  apply hj.norm.mono'
  · exact ((continuous_exp.comp ((continuous_const.sub continuous_id).abs.neg)).aestronglyMeasurable).mul
      hj.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun y => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))

end
end PersymmetricExtremals.Chains.GroundState
