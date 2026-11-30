import PersymmetricExtremals.Chains.Packing.Blocks
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PersymmetricExtremals.Chains.Continuum.Transport
import PersymmetricExtremals.Chains.Continuum.AtomicOperator

/-!(v) applied to the explicit interval-to-atom coupling.
-/
namespace PersymmetricExtremals.Chains.Packing
noncomputable section
open MeasureTheory Real Set
open scoped BigOperators NNReal
set_option backward.isDefEq.respectTransparency false

namespace Blocks
variable {ι : Type*} [Fintype ι] (B : Blocks ι)

/-- One cell of mass-moving coupling. -/
def couplingCell (y : ι → ℝ) (i : ι) : Measure (ℝ × ℝ) :=
  (Real.toNNReal (B.height i^2) •
    ((volume.restrict (Ioc (B.left i) (B.right i))).map (fun x : ℝ => (x,y i))) : Measure (ℝ × ℝ))

/-- The instance `IsFiniteMeasure (B.couplingCell y i)`.
-/
instance couplingCell_finite (y : ι → ℝ) (i : ι) : IsFiniteMeasure (B.couplingCell y i) := by
  let : IsFiniteMeasure (volume.restrict (Ioc (B.left i) (B.right i))) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_Ioc]; exact ENNReal.ofReal_ne_top)
  unfold couplingCell
  infer_instance

/-- The coupling measure on `ℝ × ℝ`, the sum of the cell couplings. -/
def coupling (y : ι → ℝ) : Measure (ℝ × ℝ) := ∑ i, B.couplingCell y i

/-- The instance `IsFiniteMeasure (B.coupling y)`.
-/
instance coupling_finite (y : ι → ℝ) : IsFiniteMeasure (B.coupling y) := by unfold coupling; infer_instance

omit [Fintype ι] in
/-- Integrating against a cell is the weighted interval integral.

The identity `(∫ z, f z ∂B.couplingCell y i) = B.height i^2 • ∫ x in Ioc (B.left i) (B.right
i), f (x,y i)`.
-/
theorem couplingCell_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ι → ℝ) (i : ι) (f : ℝ × ℝ → E) (hf : Continuous f) :
    (∫ z, f z ∂B.couplingCell y i) = B.height i^2 • ∫ x in Ioc (B.left i) (B.right i), f (x,y i) := by
  rw [couplingCell,integral_smul_nnreal_measure]
  have hmap : Measurable (fun x : ℝ => (x,y i)) := measurable_id.prodMk measurable_const
  rw [integral_map hmap.aemeasurable hf.aestronglyMeasurable]
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _)]

omit [Fintype ι] in
/-- Integrability: `Integrable f (B.couplingCell y i)`. -/
theorem couplingCell_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ι → ℝ) (i : ι) (f : ℝ × ℝ → E) (hf : Continuous f) :
    Integrable f (B.couplingCell y i) := by
  have hmap : Measurable (fun x : ℝ => (x,y i)) := measurable_id.prodMk measurable_const
  have hi : IntegrableOn (fun x : ℝ => f (x,y i)) (Ioc (B.left i) (B.right i)) volume :=
    (hf.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact ((integrable_map_measure hf.aestronglyMeasurable hmap.aemeasurable).mpr hi).smul_measure_nnreal

/-- The identity `(∫ z, f z ∂B.coupling y) = ∑ i, B.height i^2 • ∫ x in Ioc (B.left i) (B.right
i), f (x,y i)`.
-/
theorem coupling_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ι → ℝ) (f : ℝ × ℝ → E) (hf : Continuous f) :
    (∫ z, f z ∂B.coupling y) = ∑ i, B.height i^2 • ∫ x in Ioc (B.left i) (B.right i), f (x,y i) := by
  rw [coupling,integral_finsetSum_measure (fun i _ => B.couplingCell_integrable y i f hf)]
  exact Finset.sum_congr rfl (fun i _ => B.couplingCell_integral y i f hf)

open PersymmetricExtremals.Chains.Continuum

/-- The identity `measureOperator ((B.coupling y).map Prod.snd) = atomicOperator (fun i =>
B.height i^2 * (B.right i-B.left i)) y`.
-/
theorem coupling_second_operator (y : ι → ℝ) :
    measureOperator ((B.coupling y).map Prod.snd) =
      atomicOperator (fun i => B.height i^2 * (B.right i-B.left i)) y := by
  rw [measureOperator,integral_map measurable_snd.aemeasurable featureProjection_continuous.aestronglyMeasurable]
  rw [B.coupling_integral y (fun z => featureProjection z.2) (featureProjection_continuous.comp continuous_snd)]
  unfold atomicOperator
  apply Finset.sum_congr rfl
  intro i _
  change B.height i^2 • (∫ _x : ℝ in Ioc (B.left i) (B.right i), featureProjection (y i)) = _
  rw [integral_const]
  simp only [measureReal_def,Measure.restrict_apply_univ,volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (B.left_le_right i)),smul_smul]

/-- The identity `measureOperator ((B.coupling y).map Prod.fst) = densityOperator
B.closedDensity`.
-/
theorem coupling_first_operator (y : ι → ℝ) :
    measureOperator ((B.coupling y).map Prod.fst) = densityOperator B.closedDensity := by
  rw [measureOperator,integral_map measurable_fst.aemeasurable featureProjection_continuous.aestronglyMeasurable]
  rw [B.coupling_integral y (fun z => featureProjection z.1) (featureProjection_continuous.comp continuous_fst)]
  have ha : densityOperator B.closedDensity = densityOperator B.density := by
    apply integral_congr_ae
    filter_upwards [B.closedDensity_ae] with x hx
    rw [hx]
  rw [ha]
  change _ = ∫ x, (∑ i, (Ioc (B.left i) (B.right i)).indicator (fun _ => B.height i^2) x) • featureProjection x
  have he : (fun x => (∑ i, (Ioc (B.left i) (B.right i)).indicator (fun _ => B.height i^2) x) • featureProjection x) =
      (fun x => ∑ i, (Ioc (B.left i) (B.right i)).indicator (fun _ => B.height i^2) x • featureProjection x) :=
    funext (fun x => Finset.sum_smul (s := Finset.univ)
      (f := fun i => (Ioc (B.left i) (B.right i)).indicator (fun _ => B.height i^2) x) (x := featureProjection x))
  rw [he,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    have he (x : ℝ) : (Ioc (B.left i) (B.right i)).indicator (fun _ => B.height i^2) x • featureProjection x =
        (Ioc (B.left i) (B.right i)).indicator (fun x => B.height i^2 • featureProjection x) x := by
      by_cases hx : x ∈ Ioc (B.left i) (B.right i)
      · rw [indicator_of_mem hx,indicator_of_mem hx]
      · rw [indicator_of_notMem hx,indicator_of_notMem hx]
        exact zero_smul ℝ (featureProjection x)
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioc,integral_smul]
  · intro i _
    exact densityOperator_integrable ((integrableOn_const (hs := by rw [volume_Ioc]; exact ENNReal.ofReal_ne_top) :
      IntegrableOn (fun _ : ℝ => B.height i^2) (Ioc (B.left i) (B.right i)) volume).integrable_indicator measurableSet_Ioc)

end Blocks
end
end PersymmetricExtremals.Chains.Packing
