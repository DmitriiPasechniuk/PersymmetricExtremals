import PersymmetricExtremals.Chains.StringMeasure.CutResidualVariational
import Mathlib.MeasureTheory.Integral.Prod

namespace PersymmetricExtremals.Chains.StringMeasure

open Real Set MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

theorem bridgeTest_joint_measurable : Measurable (fun x : UnitPoint×UnitPoint => bridgeTest x.1 x.2) := by
  have h₁ : Measurable (fun x : UnitPoint×UnitPoint => (x.1:ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have h₂ : Measurable (fun x : UnitPoint×UnitPoint => (x.2:ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have hi : Measurable (fun x : UnitPoint×UnitPoint => if (x.1:ℝ)<x.2 then (1:ℝ) else 0) :=
    measurable_const.ite (measurableSet_lt h₁ h₂) measurable_const
  have hw : Continuous bridgeWeight := by unfold bridgeWeight; fun_prop
  change Measurable (fun x : UnitPoint×UnitPoint =>
    ((x.2:ℝ)-(if (x.1:ℝ)<x.2 then (1:ℝ) else 0))/bridgeWeight x.2)
  exact (h₂.sub hi).div (hw.measurable.comp h₂)

variable (θ : Measure UnitPoint)

local instance : MeasurableSpace (BridgeL2 θ) := borel _
local instance : BorelSpace (BridgeL2 θ) := ⟨rfl⟩

variable [IsProbabilityMeasure θ]

private theorem bridgeCut_dist_measurable (v : BridgeL2 θ) :
    Measurable (fun p : UnitPoint => dist (bridgeCut θ p) v) := by
  have hMeas : Measurable (fun x : UnitPoint×UnitPoint => (bridgeTest x.1 x.2-v x.2)^2) :=
    (bridgeTest_joint_measurable.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).pow_const 2
  have hInt : Measurable (fun p : UnitPoint => ∫ s, (bridgeTest p s-v s)^2 ∂θ) :=
    hMeas.stronglyMeasurable.integral_prod_right'.measurable
  have he (p : UnitPoint) : ‖bridgeCut θ p-v‖^2=∫ s, (bridgeTest p s-v s)^2 ∂θ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (bridgeCut θ p) v,(bridgeCut_memLp θ p).coeFn_toLp] with s hs hu
    change ⟪(bridgeCut θ p-v : BridgeL2 θ) s,(bridgeCut θ p-v : BridgeL2 θ) s⟫_ℝ = _
    rw [hs]
    change ⟪bridgeCut θ p s-v s,bridgeCut θ p s-v s⟫_ℝ=(bridgeTest p s-v s)^2
    rw [show bridgeCut θ p s=bridgeTest p s from hu]
    simp [pow_two]
  have hRep : (fun p : UnitPoint => dist (bridgeCut θ p) v)=
      fun p : UnitPoint => sqrt (∫ s, (bridgeTest p s-v s)^2 ∂θ) := by
    funext p
    rw [dist_eq_norm,← he p,sqrt_sq (norm_nonneg _)]
  rw [hRep]
  exact continuous_sqrt.measurable.comp hInt

/-- The interval cut, as a vector in the probability measure's Hilbert space. -/
theorem bridgeCut_measurable : Measurable (bridgeCut θ) := by
  let _ : Fact ((2:ℝ≥0∞)≠∞) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (BridgeL2 θ) := inferInstance
  apply measurable_of_isOpen
  intro U hU
  let 𝒞 : Set (Set (BridgeL2 θ)) := {B | ∃ c : BridgeL2 θ, ∃ r : ℝ, B=Metric.ball c r ∧ B⊆U}
  have hO : ∀ B∈𝒞, IsOpen B := by
    rintro B ⟨c,r,rfl,_⟩
    exact Metric.isOpen_ball
  have hUnion : ⋃₀ 𝒞=U := by
    ext x
    constructor
    · rintro ⟨B,⟨_,_,_,hB⟩,hx⟩
      exact hB hx
    · intro hx
      obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
      exact ⟨Metric.ball x r,⟨x,r,rfl,hB⟩,Metric.mem_ball_self hr⟩
  obtain ⟨𝒟,hc,hd,he⟩ := isOpen_sUnion_countable 𝒞 hO
  rw [← hUnion,← he,preimage_sUnion]
  apply MeasurableSet.biUnion hc
  intro B hB
  obtain ⟨c,r,rfl,_⟩ := hd hB
  exact measurableSet_lt (bridgeCut_dist_measurable θ c) measurable_const

theorem bridgeDiagonal_measurable (h : ℝ) : Measurable (bridgeDiagonal θ h) := by
  let _ : Fact ((2:ℝ≥0∞)≠∞) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (BridgeL2 θ) := inferInstance
  let u := bridgeCut θ
  have hu : Measurable u := bridgeCut_measurable θ
  have hv : Measurable (fun p => bridgeInverse θ h (u p)) := (bridgeInverse θ h).continuous.measurable.comp hu
  have hI : Continuous (fun x : BridgeL2 θ×BridgeL2 θ => ⟪x.1,x.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  exact measurable_const.add (measurable_const.mul (hI.measurable.comp (hu.prodMk hv)))

end
end PersymmetricExtremals.Chains.StringMeasure
