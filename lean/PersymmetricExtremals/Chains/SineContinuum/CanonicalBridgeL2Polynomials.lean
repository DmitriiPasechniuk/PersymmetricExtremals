import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeLegendreMode
import PersymmetricExtremals.Chains.SineContinuum.LegendreHilbertBasis

namespace PersymmetricExtremals.Chains.SineContinuum

open Polynomial MeasureTheory Set StringMeasure
open scoped ENNReal

noncomputable section

attribute [local instance] Measure.Subtype.measureSpace

private def includeUnitPoint (s : UnitPoint) : LegendreInterval := ⟨s,Ioo_subset_Icc_self s.property⟩

private theorem includeUnitPoint_embedding : MeasurableEmbedding includeUnitPoint := by
  refine ⟨fun _ _ h => Subtype.ext (congrArg (Subtype.val : LegendreInterval → ℝ) h), ?_, ?_⟩
  · exact (continuous_subtype_val.subtype_mk _).measurable
  · intro s hs
    rw [← (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image, image_image]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.2 hs

private theorem includeUnitPoint_measurePreserving : MeasurePreserving includeUnitPoint
    canonicalBridgeMeasure (volume : Measure LegendreInterval) := by
  refine ⟨includeUnitPoint_embedding.measurable,?_⟩
  apply (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective
  rw [Measure.map_map measurable_subtype_coe includeUnitPoint_embedding.measurable]
  change canonicalBridgeMeasure.map Subtype.val =
    (volume.comap (Subtype.val : LegendreInterval → ℝ)).map Subtype.val
  rw [canonicalBridgeMeasure_map,unitMeasure,map_comap_subtype_coe measurableSet_Icc,
    restrict_Ioo_eq_restrict_Icc]

private theorem includeUnitPointLp_surjective : Function.Surjective
    (Lp.compMeasurePreserving (E := ℝ) (p := 2) includeUnitPoint includeUnitPoint_measurePreserving) := by
  intro g
  let G : LegendreInterval → ℝ := Function.extend includeUnitPoint g 0
  have he : G ∘ includeUnitPoint = (g : UnitPoint → ℝ) := by
    funext x
    exact includeUnitPoint_embedding.injective.extend_apply _ _ _
  have hm : MemLp G 2 (volume : Measure LegendreInterval) := by
    rw [← includeUnitPoint_measurePreserving.map_eq,includeUnitPoint_embedding.memLp_map_measure_iff,he]
    exact Lp.memLp g
  refine ⟨hm.toLp G,?_⟩
  rw [Lp.toLp_compMeasurePreserving]
  apply Lp.ext
  filter_upwards [(hm.comp_measurePreserving includeUnitPoint_measurePreserving).coeFn_toLp] with x hx
  exact hx.trans (congrFun he x)

/-- The polynomial embedding transported to the open Lebesgue interval. -/
def canonicalBridgePolynomialL2 : Polynomial ℝ →ₗ[ℝ] BridgeL2 canonicalBridgeMeasure :=
  (Lp.compMeasurePreservingₗ ℝ includeUnitPoint includeUnitPoint_measurePreserving).comp polynomialL2

theorem canonicalBridgePolynomialL2_dense : DenseRange canonicalBridgePolynomialL2 :=
  includeUnitPointLp_surjective.denseRange.comp polynomialL2_denseRange
    (Lp.isometry_compMeasurePreserving includeUnitPoint_measurePreserving).continuous

theorem canonicalBridgePolynomialL2_ae (P : Polynomial ℝ) :
    canonicalBridgePolynomialL2 P =ᵐ[canonicalBridgeMeasure] fun s : UnitPoint => P.eval (s:ℝ) := by
  exact (Lp.coeFn_compMeasurePreserving (polynomialL2 P) includeUnitPoint_measurePreserving).trans
    (includeUnitPoint_measurePreserving.quasiMeasurePreserving.ae_eq_comp (polynomialL2_ae P))

/-- Positive-degree shifted Legendre derivatives span all real polynomials. -/
theorem shifted_derivative_span :
    Submodule.span ℝ (range (fun n : ℕ => (shifted (n+1)).derivative))=⊤ := by
  let D : Polynomial.Sequence ℝ := {
    elems' := fun n => (shifted (n+1)).derivative
    degree_eq' := fun n => by
      have hd : (shifted (n+1)).natDegree=n+1 := natDegree_eq_of_degree_eq_some (shifted_degree _)
      rw [Polynomial.degree_derivative (by omega),hd,Nat.add_sub_cancel] }
  let B := D.basis (fun n => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (D.ne_zero n)))
  have hB : (fun n => B n) = (fun n => (shifted (n+1)).derivative) :=
    funext fun n => D.basis_eq_self _ n
  rw [← hB]
  exact B.span_eq

end
end PersymmetricExtremals.Chains.SineContinuum
