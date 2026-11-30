import PersymmetricExtremals.Chains.StringMeasure.StringGreenProbability
import PersymmetricExtremals.Chains.StringMeasure.StringPrimitiveAnalytic
import PersymmetricExtremals.Chains.StringMeasure.CutFunctional
import PersymmetricExtremals.Chains.StringMeasure.StringEnergyFactor

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Interval InnerProductSpace

noncomputable section

private theorem bridgeLinearCut_measurable (p : ℝ) : Measurable (bridgeLinearCut p) :=
  measurable_id.sub (measurable_const.ite measurableSet_Ioi measurable_const)

private theorem bridgeTest_linearCut (p s : UnitPoint) :
    bridgeTest p s = bridgeLinearCut p s / bridgeWeight s := by
  simp only [bridgeTest,bridgeLinearCut,indicator_apply,mem_Iio]

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- The Green column at a non-atomic quantile cut gives the
solution of the shifted bridge equation. -/
theorem stringExpGreen_bridge_diagonal (p : UnitPoint) (hp : stringTheta m hm hc {(p:ℝ)} = 0) :
    let y := stringQuantile m hm hc p
    coupling m*varpi m hm*stringExpGreen m hm hc y y =
      bridgeDiagonal (stringThetaUnit m hm hc) (stringShape m hm hc) p := by
  let μ := stringMeasure m hm hc
  let Y := stringQuantile m hm hc
  let F := (cdf μ : ℝ → ℝ)
  let θ := stringThetaUnit m hm hc
  let ν := quantileMeasure μ
  let z := Y p
  let c := coupling m*varpi m hm
  let b := halfMeanDistance m hm hc
  let h := c*b
  let f := stringCenteredGreen m hm hc z
  let a := stringQuantilePrimitive m hm hc f
  let D (s : ℝ) := bridgeLinearCut p s+a s
  let w := bridgeWeight
  have hc' : 0 < c := (stringEnergy_positive_scale m hm hc).1
  have hb : 0 < b := string_halfMeanDistance_pos m hm hc
  have hh : 0 ≤ h := (mul_pos hc' hb).le
  let := stringQuantileMeasure_finite m hm hc
  let := stringTheta_probability m hm hc
  have hν : ∀ᵐ t ∂ν, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hfC : Continuous f := stringCenteredGreen_continuous m hm hc z
  have hfB : Bornology.IsBounded (range f) := stringCenteredGreen_bound m hm hc z
  have hfMean : (∫ y, f y ∂μ) = 0 := stringCenteredGreen_zero_mean m hm hc z
  have haM : Measurable a := (stringPrimitive_continuous_of_bounded m hm hc hfC hfB).measurable
  have ha0 : a 0 = 0 := stringQuantilePrimitive_zero m hm hc f
  have ha1 : a 1 = 0 := stringPrimitive_one_of_zero_mean m hm hc hfC hfMean
  have hD0 : D 0 = 0 := by unfold D bridgeLinearCut; rw [ite_eq_right (not_lt_of_ge p.property.1.le),sub_zero,ha0,add_zero]
  have hD1 : D 1 = 0 := by unfold D bridgeLinearCut; rw [ite_eq_left p.property.2,sub_self,ha1,add_zero]
  have hDM : Measurable D := (bridgeLinearCut_measurable p).add haM
  have hDI : Integrable D ν := by
    obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 hfB
    have hMb (y : ℝ) : |f y| ≤ M := by
      simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hM (mem_range_self y)
    apply memLp_one_iff_integrable.1
    refine MemLp.of_bound hDM.aestronglyMeasurable (1+M*1) ?_
    filter_upwards [hν] with q hq
    have hpq := Ioo_subset_Icc_self hq
    have hm₀ : 0 ≤ M := (abs_nonneg _).trans (hMb 0)
    rw [Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    apply add_le_add (bridgeLinearCut_abs_le_one p hpq)
    exact (stringPrimitive_bound_of_zero_mean m hm hc hfC hfB hfMean hMb hpq).trans
      (mul_le_mul_of_nonneg_left ((min_le_left q (1-q)).trans hq.2.le) hm₀)
  have hD (y : ℝ) : stringExpGreenSlope m hm hc z y = D (F y) :=
    stringGreenSlope_centered_probability m hm hc p hp y
  have hfCut (q : UnitPoint) (hq : stringTheta m hm hc {(q:ℝ)} = 0) :
      f (Y q) = c*∫ t, bridgeLinearCut q t*D t ∂ν := by
    have hQ := stringCenteredGreen_at_quantile m hm hc z q hq
    change f (Y q) = c*∫ y, stringExpGreenSlope m hm hc z y*bridgeLinearCut q (F y) at hQ
    simp_rw [hD,mul_comm (D _)] at hQ
    have hJ := quantileMeasure_integral_cdf (μ := μ)
      ((bridgeLinearCut_measurable q).mul hDM)
      (by rw [Pi.mul_apply,hD0,mul_zero]) (by rw [Pi.mul_apply,hD1,mul_zero])
    change (∫ t, bridgeLinearCut q t*D t ∂ν) =
      ∫ y, bridgeLinearCut q (F y)*D (F y) at hJ
    rw [← hJ] at hQ
    exact hQ
  have hfAE : (fun q => f (Y q)) =ᵐ[unitMeasure] fun q => c*
      ∫ t, bridgeLinearCut q t*D t ∂ν := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
      ae_no_atoms_unitMeasure (stringTheta m hm hc)] with q hq hAtom
    exact hfCut ⟨q,hq⟩ hAtom
  have ha (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      a s = -c*∫ t, (min s t-s*t)*D t ∂ν := by
    unfold a stringQuantilePrimitive
    have hf' := (Measure.restrict_le_self (μ := unitMeasure) (s := Iic s)).absolutelyContinuous.ae_le hfAE
    rw [integral_congr_ae hf',integral_const_mul,integral_bridgeLinearCut ν hν hDI hs]
    ring
  let v (s : UnitPoint) := D s/w s
  have hv : MemLp v 2 θ := by
    have hC := bridgeCut_memLp θ p
    have hA := stringPrimitive_div_weight_memLp m hm hc hfC hfB hfMean
    convert hC.add hA using 1
    funext s
    change D s/w s = bridgeTest p s + a s/w s
    change (bridgeLinearCut p s+a s)/w s = bridgeTest p s + a s/w s
    rw [add_div,bridgeTest_linearCut]
  let ψ : BridgeL2 θ := hv.toLp v
  let u := bridgeCut θ p
  have hvRep : ψ =ᵐ[θ] v := hv.coeFn_toLp
  have huRep : u =ᵐ[θ] (fun s => bridgeLinearCut p s / w s) := by
    exact (bridgeCut_memLp θ p).coeFn_toLp.trans (Eventually.of_forall fun s => bridgeTest_linearCut p s)
  have hkInt (s : UnitPoint) :
      (∫ t : UnitPoint, bridgeKernel s t*ψ t ∂θ) =
        (∫ t : UnitPoint, bridgeKernel s t*v t ∂θ) := by
    apply integral_congr_ae
    filter_upwards [hvRep] with t ht
    rw [ht]
  have hEq : bridgeShift θ h ψ = u := by
    have he : bridgeShift θ h ψ = ψ+h • bridgeIntegralOperator θ ψ := by
      simp [bridgeShift]
    rw [he]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ψ (h • bridgeIntegralOperator θ ψ),
      Lp.coeFn_smul h (bridgeIntegralOperator θ ψ),bridgeIntegralOperator_ae θ ψ,
      huRep,hvRep] with s hs1 hs2 hs3 huS hvS
    rw [hs1,Pi.add_apply,hs2,Pi.smul_apply,hs3,huS,hvS,hkInt]
    have hA := ha (s:ℝ) (Ioo_subset_Icc_self s.property)
    have hI := stringBridge_integral_of_primitive m hm hc hDM s
    rw [← hI] at hA
    change a s = -c*((b*w s)*∫ t : UnitPoint, bridgeKernel s t*v t ∂θ) at hA
    change D s/w s+h*(∫ t : UnitPoint, bridgeKernel s t*v t ∂θ) =
      bridgeLinearCut p s/w s
    change (bridgeLinearCut p s+a s)/w s+h*(∫ t : UnitPoint, bridgeKernel s t*v t ∂θ) =
      bridgeLinearCut p s/w s
    rw [add_div,hA]
    have hw : w s ≠ 0 := (bridgeWeight_pos s.property).ne'
    let I : ℝ := ∫ t : UnitPoint, bridgeKernel s t*v t ∂θ
    change bridgeLinearCut p s/w s+(-c*((b*w s)*I))/w s+h*I =
      bridgeLinearCut p s/w s
    field_simp [hw]
    unfold h
    ring
  have hInv : bridgeInverse θ h u = ψ := by
    have he := Ring.inverse_mul_cancel (bridgeShift θ h) (bridgeShift_isUnit θ hh)
    have hf := congrArg (fun T : BridgeL2 θ →L[ℝ] BridgeL2 θ => T ψ) he
    change bridgeInverse θ h (bridgeShift θ h ψ) = ψ at hf
    rwa [hEq] at hf
  have hCut := hfCut p hp
  have hI := stringStieltjes_weighted_integral m hm hc
    (fun s => bridgeLinearCut p s*D s) MeasurableSet.univ
  rw [Measure.restrict_univ,Measure.restrict_univ] at hI
  have hJ : (∫ t, bridgeLinearCut p t*D t / w t^2 ∂stringTheta m hm hc) =
      inner ℝ u ψ := by
    have hM : Measurable (fun t => bridgeLinearCut p t*D t / w t^2) := by
      apply ((bridgeLinearCut_measurable p).mul hDM).div
      unfold w bridgeWeight
      fun_prop
    rw [← stringThetaUnit_map m hm hc,
      integral_map measurable_subtype_coe.aemeasurable hM.aestronglyMeasurable]
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [huRep,hvRep] with s hs1 hs2
    rw [hs1,hs2]
    change bridgeLinearCut p s*D s / (w s)^2 =
      inner ℝ (bridgeLinearCut p s/w s) (D s/w s)
    rw [Real.inner_apply,div_mul_div_comm,pow_two]
  rw [hI,hJ] at hCut
  change c*stringExpGreen m hm hc z z = bridgeDiagonal θ h p
  unfold bridgeDiagonal
  change c*stringExpGreen m hm hc z z = 1+h*inner ℝ u (bridgeInverse θ h u)
  rw [hInv]
  change c*stringExpGreen m hm hc z z-1 = c*(b*inner ℝ u ψ) at hCut
  unfold h
  linarith only [hCut]

end
end PersymmetricExtremals.Chains.StringMeasure
