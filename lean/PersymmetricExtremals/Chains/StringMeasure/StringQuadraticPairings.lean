import PersymmetricExtremals.Chains.StringMeasure.StringGapAveraging
import PersymmetricExtremals.Chains.StringMeasure.BridgeCutAdjoint

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal Interval Topology InnerProductSpace
noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem stringQuantileSlope_pairing {g : ℝ → ℝ} (hg : StringMeanZeroDomain m hm hc g)
    (p : UnitPoint) (hp : stringTheta m hm hc {(p:ℝ)}=0) :
    g (stringQuantile m hm hc p) =
      halfMeanDistance m hm hc*
        ⟪bridgeCut (stringThetaUnit m hm hc) p,stringQuantileSlopeLp m hm hc hg.1⟫_ℝ := by
  let μ := stringMeasure m hm hc
  let θ := stringTheta m hm hc
  let Θ := stringThetaUnit m hm hc
  let b := halfMeanDistance m hm hc
  let P := (cdf μ : ℝ → ℝ)
  let Φ := stringQuantileSlope m hm hc g
  let φ := stringQuantileSlopeLp m hm hc hg.1
  let H (q : ℝ) := stringSlopeExtend Φ q*bridgeTest p q
  have hTest : Measurable (bridgeTest p) := by
    have hLinear : Measurable (bridgeLinearCut p) :=
      measurable_id.sub (measurable_const.ite measurableSet_Ioi measurable_const)
    have hW : Measurable bridgeWeight := by unfold bridgeWeight; fun_prop
    convert hLinear.div hW using 1
    funext s
    simp only [bridgeTest,bridgeLinearCut,indicator_apply,mem_Iio,Pi.div_apply]
  have hH : Measurable H :=
    (stringSlopeExtend_measurable (stringQuantileSlope_measurable m hm hc hg.1)).mul hTest
  have hPhys (x : ℝ) : stringPhysicalSlope m hm hc (stringQuantileSlope m hm hc g) x*
      bridgeLinearCut p ((cdf (stringMeasure m hm hc) : ℝ → ℝ) x)=
      bridgeWeight ((cdf (stringMeasure m hm hc) : ℝ → ℝ) x)^2*
        H ((cdf (stringMeasure m hm hc) : ℝ → ℝ) x) := by
    change stringPhysicalSlope m hm hc Φ x*bridgeLinearCut p (P x)=bridgeWeight (P x)^2*H (P x)
    by_cases hx : P x∈Ioo (0:ℝ) 1
    · have hL := (stringMeanZero_cut_kernel p ⟨P x,hx⟩ ⟨P x,hx⟩).1
      change bridgeLinearCut p (P x)=bridgeWeight (P x)*bridgeTest p (P x) at hL
      rw [hL]
      unfold stringPhysicalSlope H P
      ring
    have hE : P x=0 ∨ P x=1 := by
      have h₀ := cdf_nonneg μ x
      have h₁ := cdf_le_one μ x
      rcases h₀.eq_or_lt with h|h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm h₁ (le_of_not_gt fun h' => hx ⟨h,h'⟩))
    change bridgeWeight (P x)*stringSlopeExtend Φ (P x)*bridgeLinearCut p (P x)=_
    rcases hE with h|h <;> norm_num [h,bridgeWeight]
  have hCut : (∫ q, H q ∂θ)=bridgeCutPair Θ φ p := by
    show (∫ q, H q ∂stringTheta m hm hc) = _
    rw [← stringThetaUnit_map,stringSlope_measurableEmbedding.integral_map]
    apply integral_congr_ae
    filter_upwards [stringQuantileSlopeLp_coeFn m hm hc hg.1] with q hq
    change stringSlopeExtend Φ q*bridgeTest p q=φ q*bridgeTest p q
    rw [hq,stringSlopeExtend_apply]
  rw [stringMeanZero_quantile_evaluation m hm hc hg p hp,
    stringQuantileSlope_integral_cut m hm hc hg.1 p]
  simp_rw [hPhys]
  rw [stringSlope_weighted_integral_volume m hm hc hH,hCut,bridgeCutPair_eq_inner]

theorem stringQuantileSlope_mass {g : ℝ → ℝ} (hg : StringMeanZeroDomain m hm hc g) :
    let φ := stringQuantileSlopeLp m hm hc hg.1
    let θ := stringThetaUnit m hm hc
    (∫ x, (g x)^2 ∂stringMeasure m hm hc) =
      (halfMeanDistance m hm hc)^2*⟪φ,bridgeIntegralOperator θ φ⟫_ℝ := by
  intro φ θ
  let μ := stringMeasure m hm hc
  let Y := stringQuantile m hm hc
  let b := halfMeanDistance m hm hc
  have hY : AEMeasurable Y unitMeasure :=
    (aemeasurable_restrict_iff_comap_subtype measurableSet_Ioo).2
      (quantile_measurableOnUnit (μ := μ)).aemeasurable
  have hg2 : AEStronglyMeasurable (fun x => (g x)^2) (unitMeasure.map Y) :=
    ((stringFormDomain_continuous m hm hc hg.1).pow 2).aestronglyMeasurable
  have hAE : (fun p => g (Y p)) =ᵐ[unitMeasure] fun p => b*bridgeCutPair θ φ p := by
    have : IsProbabilityMeasure (stringTheta m hm hc) := stringTheta_probability m hm hc
    filter_upwards [(show ∀ᵐ p ∂unitMeasure, p∈Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo),
      ae_no_atoms_unitMeasure (stringTheta m hm hc)] with p hp hAtom
    have h := stringQuantileSlope_pairing m hm hc hg ⟨p,hp⟩ hAtom
    rw [← bridgeCutPair_eq_inner] at h
    exact h
  change (∫ x, (g x)^2 ∂μ)=_
  rw [← show unitMeasure.map Y=μ from quantile_map_volume (μ := μ),integral_map hY hg2,
    (bridgeCutPair_mass θ φ).2.2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hAE] with p hp
  change (g (Y p))^2=b^2*(bridgeCutPair θ φ p)^2
  rw [hp,mul_pow]

end
end PersymmetricExtremals.Chains.StringMeasure
