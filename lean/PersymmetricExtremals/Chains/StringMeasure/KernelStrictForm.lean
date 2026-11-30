import PersymmetricExtremals.Chains.StringMeasure.EigenfunctionODE

namespace PersymmetricExtremals.Chains.StringMeasure

open GroundState Sobolev MeasureTheory Filter Set Real
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The exponential-kernel form is strictly positive on nonzero weighted
vectors. Its convolution determines the source by the equation. -/
theorem kernel_inner_pos (m : Continuum.PackingDensity) {g : m.space} (hg : g ≠ 0) :
    0 < ⟪g,m.kernel g⟫_ℝ := by
  let A := m.evaluation
  have hform : ⟪g,m.kernel g⟫_ℝ = ‖A.adjoint g‖^2 := by
    change ⟪g,A (A.adjoint g)⟫_ℝ = _
    rw [← A.adjoint_inner_left,real_inner_self_eq_norm_sq]
  rw [hform]
  apply sq_pos_of_pos
  rw [norm_pos_iff]
  intro hzero
  let j (x : ℝ) := m.value x*g x
  have hj : Integrable j := by
    have hi : Integrable g m.measure := (Lp.memLp g).integrable (by norm_num)
    have h := (integrable_withDensity_iff_integrable_smul' m.measurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).1 hi
    have he : (fun x => (ENNReal.ofReal (m.value x)).toReal • (g x)) = j := by
      funext x
      change (ENNReal.ofReal (m.value x)).toReal • (g x) = m.value x*g x
      rw [ENNReal.toReal_ofReal (m.nonneg x),smul_eq_mul]
    rwa [he] at h
  have hu : packingRep (convolution j) = 0 := by
    funext x
    rw [convolution_rep hj]
    have H := m.evaluation_adjoint_rep g x
    change packingRep (A.adjoint g) x = _ at H
    rw [hzero, ← packing_reproducing, inner_zero_right] at H
    change (0:ℝ) = (∫ y, exp (-|x-y|)*g y ∂volume.withDensity (fun y => ENNReal.ofReal (m.value y))) at H
    rw [integral_withDensity_eq_integral_toReal_smul m.measurable.ennreal_ofReal
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at H
    refine (integral_congr_ae ?_).trans H.symm
    exact Eventually.of_forall fun y => by
      change exp (-|x-y|)*j y = (ENNReal.ofReal (m.value y)).toReal • (exp (-|x-y|)*g y)
      rw [ENNReal.toReal_ofReal (m.nonneg y),smul_eq_mul]
      dsimp only [j]
      ring
  have hd : convolutionSlope j = 0 := by
    funext x
    have H := convolution_hasDerivAt hj x
    rw [hu] at H
    exact H.unique (hasDerivAt_const x (0:ℝ))
  have hjz : ∀ᵐ x, j x = 0 := by
    filter_upwards [convolution_second_derivative_ae hj] with x hx
    rw [hd,hu] at hx
    have h := hx.unique (hasDerivAt_const x (0:ℝ))
    change (0:ℝ)-2*j x = 0 at h
    linarith
  have hgz : (g : ℝ → ℝ) =ᵐ[m.measure] 0 := by
    apply (ae_withDensity_iff m.measurable.ennreal_ofReal).2
    filter_upwards [hjz] with x hx hp
    have hmx : m.value x ≠ 0 := fun h => hp (by simp [h])
    exact (mul_eq_zero.mp hx).resolve_left hmx
  have hzero' : ((0:m.space) : ℝ → ℝ) =ᵐ[m.measure] 0 := Lp.coeFn_zero ℝ 2 m.measure
  exact hg (Lp.ext (hgz.trans hzero'.symm))

end
end PersymmetricExtremals.Chains.StringMeasure
