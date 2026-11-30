import PersymmetricExtremals.Chains.SineContinuum.SpatialDirichletGreen

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

theorem spatialDirichletGreen_continuousOn {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    ContinuousOn (spatialDirichletGreen s) (Icc 0 1) := by
  intro p hp
  have hmin : ‖min s p‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min hs.1.le hp.1)]
    exact (min_le_left _ _).trans_lt hs.2
  have hmax : ‖1-max s p‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (max_le hs.2.le hp.2))]
    exact sub_lt_self _ (hs.1.trans_le (le_max_left _ _))
  apply ContinuousAt.continuousWithinAt
  have hL := (spatialDirichletLeft_continuousAt hmin).comp
    (continuousAt_const.min continuousAt_id)
  have hQ : Continuous (fun q : ℝ => 1-max s q) :=
    continuous_const.sub (continuous_const.max continuous_id)
  have hR : ContinuousAt (fun q => spatialDirichletLeft (1-max s q)) p :=
    ContinuousAt.comp (f := fun q : ℝ => 1-max s q) (g := spatialDirichletLeft)
      (spatialDirichletLeft_continuousAt hmax) hQ.continuousAt
  exact (hL.const_mul (4*π)).mul hR

/-- Away from its pole the Green kernel satisfies the differential equation. -/
theorem spatialDirichletGreen_second {s p : ℝ} (hs : s∈Ioo (0:ℝ) 1)
    (hp : p∈Ioo (0:ℝ) 1) (hne : p≠s) :
    HasDerivAt (deriv (spatialDirichletGreen s))
      (spatialDirichletGreen s p/(4*spatialWeight p^2)) p := by
  have hW := sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  have hpw := (mul_pos hp.1 (sub_pos.mpr hp.2)).ne'
  rcases lt_or_gt_of_ne hne with h|h
  · have hD := ((regularSolution.hasDerivAt_value p hp).const_mul π).mul_const
      (spatialDirichletLeft (1-s))
    have hE : π*regularSolution.firstDerivative p*spatialDirichletLeft (1-s) =
        spatialDirichletGreen s p/(4*spatialWeight p^2) := by
      unfold spatialDirichletGreen
      rw [min_eq_right h.le,max_eq_left h.le,show spatialWeight p^2 = p*(1-p) from hW]
      unfold spatialDirichletLeft
      field_simp [hp.1.ne',(sub_pos.mpr hp.2).ne',hpw]
    apply (hD.congr_deriv hE).congr_of_eventuallyEq
    exact eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hp.1,h⟩) fun _ hq =>
      (spatialDirichletGreen_hasDerivAt_left hq hs).deriv
  · have hD := ((regularSolution.hasDerivAt_value (1-p) (reflect_mem hp)).comp p
      ((hasDerivAt_id p).const_sub 1)).const_mul (-π*spatialDirichletLeft s)
    have hE : (-π*spatialDirichletLeft s)*(regularSolution.firstDerivative (1-p)*(-1)) =
        spatialDirichletGreen s p/(4*spatialWeight p^2) := by
      unfold spatialDirichletGreen
      rw [min_eq_left h.le,max_eq_right h.le,show spatialWeight p^2 = p*(1-p) from hW]
      unfold spatialDirichletLeft
      rw [sub_sub_cancel]
      field_simp [hp.1.ne',(sub_pos.mpr hp.2).ne',hpw]
    apply (hD.congr_deriv hE).congr_of_eventuallyEq
    exact eventually_of_mem (isOpen_Ioo.mem_nhds ⟨h,hp.2⟩) fun _ hq =>
      (spatialDirichletGreen_hasDerivAt_right hq hs).deriv

/-- The coefficient in the indicial equation vanishes at each endpoint. -/
theorem spatialDirichlet_indicial :
    Tendsto (fun p : ℝ => p^2*(1/(4*spatialWeight p^2))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun p : ℝ => (1-p)^2*(1/(4*spatialWeight p^2))) (𝓝[<] 1) (𝓝 0) ∧
    (∀ a : ℝ, a*(a-1)=0 ↔ a=0 ∨ a=1) := by
  constructor
  · have h : ContinuousAt (fun p : ℝ => p/(4*(1-p))) 0 := by fun_prop (disch := norm_num)
    have hT : Tendsto (fun p : ℝ => p/(4*(1-p))) (𝓝[>] 0) (𝓝 0) := by
      have h' := h.continuousWithinAt (s := Ioi 0)
      change Tendsto _ _ (𝓝 ((0:ℝ)/(4*(1-0)))) at h'
      simpa only [zero_div] using h'
    refine hT.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    rw [show spatialWeight p^2 = p*(1-p) from sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))]
    field_simp [hp.1.ne',(sub_pos.mpr hp.2).ne']
  constructor
  · have h : ContinuousAt (fun p : ℝ => (1-p)/(4*p)) 1 := by fun_prop (disch := norm_num)
    have hT : Tendsto (fun p : ℝ => (1-p)/(4*p)) (𝓝[<] 1) (𝓝 0) := by
      have h' := h.continuousWithinAt (s := Iio 1)
      change Tendsto _ _ (𝓝 ((1-1:ℝ)/(4*1))) at h'
      simpa only [sub_self,zero_div] using h'
    refine hT.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with p hp
    rw [show spatialWeight p^2 = p*(1-p) from sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))]
    field_simp [hp.1.ne',(sub_pos.mpr hp.2).ne']
  · intro a
    rw [mul_eq_zero,sub_eq_zero]

end
end PersymmetricExtremals.Chains.SineContinuum
