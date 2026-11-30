import PersymmetricExtremals.Chains.SineContinuum.SpatialDirichletGreen

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

private theorem spatialRegularFirst_at_zero : regularSolution.firstDerivative 0=1/4 := by
  change (∑' n : ℕ, derivativeCoefficients regularCoefficient n*(0:ℝ)^n)=1/4
  rw [tsum_eq_single 0]
  · have hc := regularCoefficient_succ 0
    norm_num [regularCoefficient_zero] at hc
    norm_num [derivativeCoefficients,hc]
  · intro n hn
    rw [zero_pow hn,mul_zero]

/-- The regular Dirichlet branch has exact order one at each reflected endpoint. -/
theorem spatialDirichletLeft_endpoint_order :
    Tendsto (fun p : ℝ => spatialDirichletLeft p/p) (𝓝[>] (0:ℝ)) (𝓝 (1/4)) ∧
    Tendsto (fun p : ℝ => spatialDirichletLeft (1-p)/(1-p)) (𝓝[<] (1:ℝ)) (𝓝 (1/4)) := by
  have hC : ContinuousAt (fun p : ℝ => (1-p)*regularSolution.firstDerivative p) 0 :=
    (continuousAt_const.sub continuousAt_id).mul (F_second_derivative_series (p := 0) (by norm_num)).continuousAt
  have hC0 : Tendsto (fun p : ℝ => (1-p)*regularSolution.firstDerivative p) (𝓝[>] (0:ℝ)) (𝓝 (1/4)) := by
    have h := hC.continuousWithinAt (s := Ioi (0:ℝ))
    change Tendsto _ _ (𝓝 ((1-0)*regularSolution.firstDerivative 0)) at h
    simpa only [spatialRegularFirst_at_zero,sub_zero,one_mul] using h
  have hL : Tendsto (fun p : ℝ => spatialDirichletLeft p/p) (𝓝[>] (0:ℝ)) (𝓝 (1/4)) := by
    refine hC0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp0 : 0<p := hp
    unfold spatialDirichletLeft
    field_simp [hp0.ne']
  refine ⟨hL,hL.comp ?_⟩
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Continuous (fun p : ℝ => 1-p) := continuous_const.sub continuous_id
    simpa only [sub_self] using (h.continuousAt (x := (1:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact sub_pos.mpr (show p<1 from hp)

end
end PersymmetricExtremals.Chains.SineContinuum
