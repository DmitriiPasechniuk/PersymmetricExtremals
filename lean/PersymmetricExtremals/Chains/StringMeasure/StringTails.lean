import PersymmetricExtremals.Chains.StringMeasure.StringInverse

namespace PersymmetricExtremals.Chains.StringMeasure

open GroundState MeasureTheory Set Filter Real
open scoped Topology ENNReal

noncomputable section

variable (m : Continuum.PackingDensity)

private theorem measure_zero_where_density_zero {s : Set ℝ} (hs : MeasurableSet s)
    (hzero : ∀ x ∈ s, m.value x = 0) : m.measure s = 0 := by
  rw [Continuum.PackingDensity.measure, withDensity_apply _ hs]
  have he : (fun x => ENNReal.ofReal (m.value x)) =ᵐ[volume.restrict s] 0 := by
    filter_upwards [ae_restrict_mem hs] with x hx
    simp [hzero x hx]
  rw [lintegral_congr_ae he]
  exact lintegral_zero

private theorem kernelEigenRep_left (g : m.space) {A x : ℝ}
    (hA : ∀ y < A, m.value y = 0) (hx : x ≤ A) :
    kernelEigenRep m g x = exp x * ∫ y, exp (-y) * g y ∂m.measure := by
  have hae : ∀ᵐ y ∂m.measure, A ≤ y := by
    rw [ae_iff]
    simp only [not_le]
    change m.measure (Iio A) = 0
    exact measure_zero_where_density_zero m measurableSet_Iio hA
  rw [kernelEigenRep, m.evaluation_adjoint_rep, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hae] with y hy
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hx.trans hy)),
    show -(y-x) = x+(-y) by ring, exp_add]
  ring

private theorem kernelEigenRep_right (g : m.space) {B x : ℝ}
    (hB : ∀ y > B, m.value y = 0) (hx : B ≤ x) :
    kernelEigenRep m g x = exp (-x) * ∫ y, exp y * g y ∂m.measure := by
  have hae : ∀ᵐ y ∂m.measure, y ≤ B := by
    rw [ae_iff]
    simp only [not_le]
    change m.measure (Ioi B) = 0
    exact measure_zero_where_density_zero m measurableSet_Ioi hB
  rw [kernelEigenRep, m.evaluation_adjoint_rep, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hae] with y hy
  rw [abs_of_nonneg (sub_nonneg.mpr (hy.trans hx)),
    show -(x-y) = (-x)+y by ring, exp_add]
  ring

theorem stringEigenRep_continuous (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) (g : m.space) : Continuous (stringEigenRep m hm hc g) := by
  let e := coordinateIso m hm hc
  have hu : Continuous (kernelEigenRep m g) :=
    continuous_const.mul (Sobolev.H1.continuous_rep (m.evaluation.adjoint g))
  have hu₀ := equation_continuous m ((normalized_ground_solutions m hm hc).1)
  exact (hu.div hu₀ (fun x => ((normalized_ground_solutions m hm hc).2.2.1 x).1.ne')).comp
    e.symm.continuous

/-- Free ends follow from the two explicit exponential tails before the
ground-state change of coordinates. -/
theorem stringEigenRep_free_ends (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) (g : m.space) :
    ∃ a b c d : ℝ, a ≤ b ∧
      (∀ y ≤ a, stringEigenRep m hm hc g y = c) ∧
      (∀ y ≥ b, stringEigenRep m hm hc g y = d) ∧
      Bornology.IsBounded (range (stringEigenRep m hm hc g)) := by
  let e := coordinateIso m hm hc
  let f := stringEigenRep m hm hc g
  obtain ⟨A,B,hAB,hA,hB⟩ := compact_support_bounds m hc
  let c := ∫ z, exp (-z) * g z ∂m.measure
  let d := (∫ z, exp z * g z ∂m.measure)/proportionality m hm
  have hground := normalized_ground_solutions m hm hc
  have hlo (y : ℝ) (hy : y ≤ e A) : f y = c := by
    have hx : e.symm y ≤ A := (e.symm.monotone hy).trans_eq (e.symm_apply_apply A)
    change kernelEigenRep m g (e.symm y)/uMinus m hm (e.symm y) = c
    rw [kernelEigenRep_left m g hA hx, hground.2.2.2.2.2.1 _ (fun z hz => hA z (hz.trans_le hx))]
    exact mul_div_cancel_left₀ c (exp_ne_zero _)
  have hhi (y : ℝ) (hy : e B ≤ y) : f y = d := by
    have hx : B ≤ e.symm y := (e.symm_apply_apply B).symm.trans_le (e.symm.monotone hy)
    change kernelEigenRep m g (e.symm y)/uMinus m hm (e.symm y) = d
    rw [kernelEigenRep_right m g hB hx, hground.2.2.2.2.1,
      hground.2.2.2.2.2.2 _ (fun z hz => hB z (hx.trans_lt hz))]
    dsimp only [d]
    field_simp [exp_ne_zero, hground.2.2.2.1.ne']
  refine ⟨e A,e B,c,d,e.monotone hAB,hlo,hhi,?_⟩
  have hK : IsCompact ({c} ∪ f '' Icc (e A) (e B) ∪ {d}) :=
    (isCompact_singleton.union (isCompact_Icc.image (stringEigenRep_continuous m hm hc g))).union
      isCompact_singleton
  apply hK.isBounded.subset
  rintro _ ⟨y,rfl⟩
  by_cases hL : y ≤ e A
  · exact Or.inl (Or.inl (hlo y hL))
  by_cases hR : e B ≤ y
  · exact Or.inr (hhi y hR)
  exact Or.inl (Or.inr ⟨y,⟨(lt_of_not_ge hL).le,(lt_of_not_ge hR).le⟩,rfl⟩)

end
end PersymmetricExtremals.Chains.StringMeasure
