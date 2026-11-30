import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalSquareIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory

noncomputable section

theorem spatialNormal_hasSum_weighted_integral {μ : Measure ℝ} (f : ℕ → ℝ → ℝ)
    (g : ℝ → ℝ) (A : ℕ → ℝ) (hg : Integrable g μ)
    (hA : Summable A) (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hB : ∀ j, ∀ᵐ p ∂μ, ‖f j p‖≤A j) :
    HasSum (fun j => ∫ p, f j p*g p ∂μ) (∫ p, (∑' j, f j p)*g p ∂μ) := by
  refine hasSum_integral_of_dominated_convergence (fun j p => A j*‖g p‖)
    (fun j => (hf j).mul hg.aestronglyMeasurable) ?_ ?_ ?_ ?_
  · intro j
    filter_upwards [hB j] with p hbp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hbp (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun p => hA.mul_right ‖g p‖
  · simpa only [tsum_mul_right] using hg.norm.const_mul (∑' j, A j)
  · have h := ae_all_iff.2 hB
    filter_upwards [h] with p hp
    exact (hA.of_norm_bounded hp).hasSum.mul_right (g p)

/-- The normal operator preserves a series with summable uniform bounds. -/
theorem spatialNormalModeOperator_hasSum (s : ℝ) (hs : s∈Ioo (0:ℝ) 1)
    (f : ℕ → ℝ → ℝ) (A : ℕ → ℝ) (hA : Summable A)
    (hf : ∀ j, ContinuousOn (f j) (Ioo (0:ℝ) 1))
    (hB : ∀ j p, p∈Ioo (0:ℝ) 1 → ‖f j p‖≤A j) :
    HasSum (fun j => spatialNormalModeOperator (f j) s)
      (spatialNormalModeOperator (fun p => ∑' j, f j p) s) := by
  have hInt := spatialNormal_F_square_integrable
  have h₁ := spatialNormal_hasSum_weighted_integral (μ := volume.restrict (Ioo (0:ℝ) s))
    f (fun p => (hypergeometricF p)^2) A (hInt.1.mono_set (Ioo_subset_Ioo_right hs.2.le))
    hA
    (fun j => ((hf j).mono (Ioo_subset_Ioo_right hs.2.le)).aestronglyMeasurable measurableSet_Ioo)
    (fun j => (ae_restrict_mem measurableSet_Ioo).mono fun _ hp => hB j _ (Ioo_subset_Ioo_right hs.2.le hp))
  have h₂ := spatialNormal_hasSum_weighted_integral (μ := volume.restrict (Ioo s 1))
    f (fun p => (spatialNormalF₂ p)^2) A (hInt.2.mono_set (Ioo_subset_Ioo_left hs.1.le))
    hA
    (fun j => ((hf j).mono (Ioo_subset_Ioo_left hs.1.le)).aestronglyMeasurable measurableSet_Ioo)
    (fun j => (ae_restrict_mem measurableSet_Ioo).mono fun _ hp => hB j _ (Ioo_subset_Ioo_left hs.1.le hp))
  exact (h₂.mul_left _).add (h₁.mul_left _)

end
end PersymmetricExtremals.Chains.SineContinuum
