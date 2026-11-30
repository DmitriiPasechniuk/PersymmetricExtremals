import PersymmetricExtremals.Chains.SineContinuum.LegendreHilbertBasis

namespace PersymmetricExtremals.Chains.SineContinuum

open MeasureTheory Set Polynomial
open scoped ENNReal

noncomputable section

attribute [local instance] Measure.Subtype.measureSpace

abbrev ClassicalLegendreInterval := Icc (-1 : ℝ) 1

instance : IsFiniteMeasure (volume : Measure ClassicalLegendreInterval) := by
  constructor
  rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- The printed weighted space has density `1 - z²` against Lebesgue measure. -/
def weightedLegendreMeasure : Measure ClassicalLegendreInterval :=
  (volume : Measure ClassicalLegendreInterval).withDensity (fun z : ClassicalLegendreInterval => ENNReal.ofReal (1 - (z : ℝ)^2))

instance : IsFiniteMeasure weightedLegendreMeasure := by
  apply isFiniteMeasure_of_le (volume : Measure ClassicalLegendreInterval)
  unfold weightedLegendreMeasure
  have h (z : ClassicalLegendreInterval) : ENNReal.ofReal (1 - (z : ℝ)^2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  simpa using MeasureTheory.withDensity_mono (μ := volume) (Filter.Eventually.of_forall h)

private def legendreCoordinate : ℝ[X] := C (1 / 2) * (1 - X)

/-- The Legendre polynomials in the variable `z ∈ [-1,1]`. -/
def legendrePolynomial (n : ℕ) : ℝ[X] := (shifted n).comp legendreCoordinate

theorem legendrePolynomial_eval (n : ℕ) (z : ℝ) :
    (legendrePolynomial n).eval z = legendre n z := by
  simp [legendrePolynomial, legendre, legendreCoordinate, div_eq_mul_inv, mul_comm]

def legendreInLp (μ : Measure ClassicalLegendreInterval) [IsFiniteMeasure μ] (n : ℕ) : Lp ℝ 2 μ :=
  ContinuousMap.toLp 2 μ ℝ ((legendrePolynomial n).toContinuousMapOn ClassicalLegendreInterval)

theorem legendre_complete (μ : Measure ClassicalLegendreInterval) [IsFiniteMeasure μ] :
    (Submodule.span ℝ (range (legendreInLp μ))).topologicalClosure = ⊤ := by
  let T : ℝ[X] →ₗ[ℝ] Lp ℝ 2 μ :=
    (ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp
      (Polynomial.toContinuousMapOnAlgHom ClassicalLegendreInterval).toLinearMap
  let S := Submodule.span ℝ (range (legendreInLp μ))
  have hd : DenseRange (Polynomial.toContinuousMapOnAlgHom ClassicalLegendreInterval) := by
    rw [denseRange_iff_closure_range, ← polynomialFunctions_coe,
      ← Subalgebra.topologicalClosure_coe, polynomialFunctions.topologicalClosure]
    rfl
  have hT : DenseRange T :=
    (ContinuousMap.toLp_denseRange ℝ μ (p := 2) ℝ (by norm_num)).comp hd
      (ContinuousMap.toLp 2 μ ℝ).continuous
  have hright : (1 - C (2 : ℝ) * X).comp legendreCoordinate = X := by
    simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, legendreCoordinate]
    rw [← mul_assoc, ← C_mul]
    norm_num
  have hspan (p : ℝ[X]) : T (p.comp legendreCoordinate) ∈ S := by
    have hp : p ∈ Submodule.span ℝ (range shifted) := by rw [shifted_span]; trivial
    induction hp using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨n, rfl⟩ := hq
      exact Submodule.subset_span (mem_range_self n)
    | zero => simpa only [zero_comp, map_zero] using S.zero_mem
    | add p q _ _ hp hq => simpa only [add_comp, map_add] using S.add_mem hp hq
    | smul c p _ hp => simpa only [smul_comp, map_smul] using S.smul_mem c hp
  have hS (p : ℝ[X]) : T p ∈ S := by
    have hp := hspan (p.comp (1 - C (2 : ℝ) * X))
    rw [comp_assoc, hright, comp_X] at hp
    exact hp
  apply top_unique
  intro v _
  have hv : v ∈ closure (range T) := by rw [hT.closure_range]; trivial
  exact closure_mono (range_subset_iff.mpr hS) hv

end
end PersymmetricExtremals.Chains.SineContinuum
