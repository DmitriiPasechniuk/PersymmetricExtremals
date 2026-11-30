import PersymmetricExtremals.Chains.StringMeasure.StringPackedAtoms

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- Jumps of the quantile, atoms of θ and gaps of the support of the string measure. -/
theorem stringQuantile_jump_gap (p : UnitPoint) :
    let μ := stringMeasure m hm hc
    let Y := stringQuantile m hm hc
    let θ := stringTheta m hm hc
    ∃ r : ℝ, Y p ≤ r ∧ Tendsto Y (𝓝[>] (p:ℝ)) (𝓝 r) ∧
      (cdf μ : ℝ → ℝ) ⁻¹' {(p:ℝ)} = Icc (Y p) r ∧
      θ.real {(p:ℝ)} = bridgeWeight p ^ 2 / halfMeanDistance m hm hc * (r - Y p) ∧
      (0 < θ {(p:ℝ)} ↔ Y p < r) ∧
      (0 < θ {(p:ℝ)} → μ (Ioo (Y p) r) = 0 ∧ (∀ y < Y p, 0 < μ (Ioc y (Y p))) ∧
        ∀ y > r, 0 < μ (Ioc r y)) := by
  intro μ Y θ
  have : IsProbabilityMeasure θ := stringTheta_probability m hm hc
  obtain ⟨r, hr, hF, hT, _, hθ, hiff⟩ := stringQuantile_gap_masses m hm hc p
  have hR : stringQuantileRight m hm hc p = r := by
    have hF' := (stringQuantileRight_properties m hm hc p).2.1
    have hle := (stringQuantileRight_properties m hm hc p).1
    rw [hF] at hF'
    exact (((Icc_eq_Icc_iff hr).mp hF').2).symm
  have hpos : 0 < θ {(p:ℝ)} ↔ 0 < θ.real {(p:ℝ)} := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨fun h => ⟨h, measure_lt_top _ _⟩, fun h => h.1⟩
  refine ⟨r, hr, hT, hF, hθ, hpos.trans hiff, fun h => ?_⟩
  obtain ⟨_, h1, h2, h3⟩ := stringQuantile_atom_gap m hm hc p h
  rw [hR] at h1 h3
  exact ⟨h1, h2, h3⟩

/-- θ is a probability measure carried by the open unit interval. -/
theorem stringTheta_unit_carried :
    IsProbabilityMeasure (stringTheta m hm hc) ∧ stringTheta m hm hc (Ioo (0:ℝ) 1)ᶜ = 0 := by
  refine ⟨stringTheta_probability m hm hc, ?_⟩
  have hac : stringTheta m hm hc ≪ quantileMeasure (stringMeasure m hm hc) := by
    rw [stringTheta_literal_formula m hm hc]
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  apply hac
  unfold quantileMeasure
  rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]

end
end PersymmetricExtremals.Chains.StringMeasure
