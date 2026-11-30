import PersymmetricExtremals.Chains.Continuum.PackingDensityDilation
import PersymmetricExtremals.Chains.StringMeasure.StringTheta
import PersymmetricExtremals.Chains.GroundState.NormalizedUniqueness

namespace PersymmetricExtremals.Chains.Continuum.PackingDensity

open GroundState StringMeasure MeasureTheory Filter

noncomputable section

theorem dilate_mass (m : PackingDensity) {c : ℝ} (hc : 0 < c) :
    (∫ x, (m.dilate c hc).value x) = c * (∫ x, m.value x) :=
  integral_const_mul _ _

theorem dilate_mass_pos (m : PackingDensity) {c : ℝ} (hc : 0 < c)
    (hm : 0 < ∫ x, m.value x) :
    0 < ∫ x, (m.dilate c hc).value x := by
  rw [m.dilate_mass hc]
  exact mul_pos hc hm

theorem dilate_compactSupport (m : PackingDensity) {c : ℝ} (hc : 0 < c)
    (h : HasCompactSupport m.value) :
    HasCompactSupport (m.dilate c hc).value := by
  rw [hasCompactSupport_iff_eventuallyEq] at h ⊢
  filter_upwards [h] with x hx
  change c * m.value x = 0
  rw [show m.value x = 0 from hx, mul_zero]

theorem dilate_coupling (m : PackingDensity) {c : ℝ} (hc : 0 < c) :
    coupling (m.dilate c hc) = coupling m / c := by
  simp only [coupling, m.dilate_eigenvalue hc, div_div, mul_comm (m.eigenvalue 0) c]

theorem dilate_normalizedEigenvalue (m : PackingDensity) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    normalizedEigenvalue (m.dilate c hc) k = normalizedEigenvalue m k := by
  simp only [normalizedEigenvalue, m.dilate_eigenvalue hc]
  exact mul_div_mul_left _ _ hc.ne'

/-- The ODE coefficient and both exterior normalizations are unchanged by dilation. -/
theorem dilate_normalized_ground_solutions (m : PackingDensity) {c : ℝ} (hc : 0 < c)
    (hm : 0 < ∫ x, m.value x) (hCompact : HasCompactSupport m.value) :
    let m' := m.dilate c hc
    let hm' := m.dilate_mass_pos hc hm
    uMinus m' hm' = uMinus m hm ∧ uPlus m' hm' = uPlus m hm := by
  intro m' hm'
  have hCoeff (x : ℝ) : coupling m' * m'.value x = coupling m * m.value x := by
    change coupling (m.dilate c hc) * (c*m.value x) = coupling m * m.value x
    rw [m.dilate_coupling hc, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
  have hODE {u : ℝ → ℝ} (h : SolvesGroundEquation m' u) : SolvesGroundEquation m u := by
    obtain ⟨d,hd,hAC,hD⟩ := h.derivative
    refine ⟨⟨d,hd,hAC,?_⟩⟩
    filter_upwards [hD] with x hx
    simpa only [hCoeff x] using hx
  obtain ⟨hL,hR,_,_,_,hMinus,hPlus⟩ :=
    normalized_ground_solutions m' hm' (m.dilate_compactSupport hc hCompact)
  have hZero {z : ℝ} (hz : m.value z = 0) : m'.value z = 0 := by
    change c * m.value z = 0
    rw [hz,mul_zero]
  exact ⟨uMinus_unique m hm hCompact (hODE hL) (fun x hx => hMinus x (fun z hz => hZero (hx z hz))),
    uPlus_unique m hm hCompact (hODE hR) (fun x hx => hPlus x (fun z hz => hZero (hx z hz)))⟩

/-- The concrete string coordinate, probability measure and shape of a dilated density. -/
theorem dilate_string_data (m : PackingDensity) {c : ℝ} (hc : 0 < c)
    (hm : 0 < ∫ x, m.value x) (hCompact : HasCompactSupport m.value) :
    let m' := m.dilate c hc
    let hm' := m.dilate_mass_pos hc hm
    let hCompact' := m.dilate_compactSupport hc hCompact
    groundProduct m' hm' = groundProduct m hm ∧
    coordinate m' hm' = coordinate m hm ∧
    varpi m' hm' = c * varpi m hm ∧
    stringDensity m' hm' hCompact' = stringDensity m hm hCompact ∧
    stringMeasure m' hm' hCompact' = stringMeasure m hm hCompact ∧
    stringQuantile m' hm' hCompact' = stringQuantile m hm hCompact ∧
    halfMeanDistance m' hm' hCompact' = halfMeanDistance m hm hCompact ∧
    stringTheta m' hm' hCompact' = stringTheta m hm hCompact ∧
    stringThetaUnit m' hm' hCompact' = stringThetaUnit m hm hCompact ∧
    stringShape m' hm' hCompact' = stringShape m hm hCompact := by
  intro m' hm' hCompact'
  obtain ⟨hL,hR⟩ := m.dilate_normalized_ground_solutions hc hm hCompact
  have hU : groundProduct m' hm' = groundProduct m hm := by
    funext x
    unfold groundProduct
    rw [hL, hR]
  have hY : coordinate m' hm' = coordinate m hm := by
    funext x
    unfold coordinate
    rw [hU]
  have hV : varpi m' hm' = c * varpi m hm := by
    calc
      _ = ∫ x, c * (m.value x * groundProduct m hm x) := by
        unfold varpi
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        change (c*m.value x)*groundProduct m' hm' x = c*(m.value x*groundProduct m hm x)
        rw [hU,mul_assoc]
      _ = _ := integral_const_mul _ _
  have hDensity : stringDensity m' hm' hCompact' = stringDensity m hm hCompact := by
    funext y
    obtain ⟨x,rfl⟩ := coordinate_surjective m hm hCompact y
    calc
      _ = stringDensity m' hm' hCompact' (coordinate m' hm' x) :=
        congrArg (stringDensity m' hm' hCompact') (congrFun hY x).symm
      _ = _ := by
        rw [stringDensity_at_coordinate, stringDensity_at_coordinate, hU, hV]
        change (c*m.value x)*groundProduct m hm x^2/(c*varpi m hm) =
          m.value x*groundProduct m hm x^2/varpi m hm
        rw [mul_assoc, mul_div_mul_left _ _ hc.ne']
  have hMeasure : stringMeasure m' hm' hCompact' = stringMeasure m hm hCompact := by
    unfold stringMeasure
    rw [hDensity]
  have hQuantile : stringQuantile m' hm' hCompact' = stringQuantile m hm hCompact := by
    unfold stringQuantile
    rw [hMeasure]
  have hDistance : halfMeanDistance m' hm' hCompact' = halfMeanDistance m hm hCompact := by
    unfold halfMeanDistance
    rw [hDensity]
  have hTheta : stringTheta m' hm' hCompact' = stringTheta m hm hCompact := by
    unfold stringTheta
    rw [hMeasure]
  have hThetaUnit : stringThetaUnit m' hm' hCompact' = stringThetaUnit m hm hCompact := by
    unfold stringThetaUnit
    rw [hTheta]
  refine ⟨hU,hY,hV,hDensity,hMeasure,hQuantile,hDistance,hTheta,hThetaUnit,?_⟩
  have hC : coupling m' = coupling m / c := m.dilate_coupling hc
  unfold stringShape
  rw [hC,hV,hDistance]
  rw [← mul_assoc (coupling m / c) c, div_mul_cancel₀ _ hc.ne']

end
end PersymmetricExtremals.Chains.Continuum.PackingDensity
