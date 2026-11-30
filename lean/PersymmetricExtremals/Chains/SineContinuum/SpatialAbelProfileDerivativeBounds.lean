import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelSlopeHigher
import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelSlopeAtOne
import Mathlib.Analysis.Analytic.Within

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology
noncomputable section

theorem spatialAbelPhi_analyticAt {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    AnalyticAt ℝ profileAbelPhi v := by
  let p := profileAbelParameter
  let q := fun v : ℝ => 1-p v
  have hs : AnalyticAt ℝ (fun v : ℝ => sqrt (1-v)) v :=
    (spatialAbel_sqrt_analyticAt (sub_pos.mpr hv.2)).comp
      (f:=fun v : ℝ => 1-v) (analyticAt_const.sub analyticAt_id)
  have hp : AnalyticAt ℝ p v := (analyticAt_const.sub hs).div_const
  have hq : AnalyticAt ℝ q v := analyticAt_const.sub hp
  have hpm := spatialAbelParameter_mem hv
  have hF := spatialAbel_hypergeometric_analyticAt (p:=p v) (by
    rw [Real.norm_of_nonneg hpm.1.le]
    exact hpm.2.trans (by norm_num))
  have hG := spatialAbel_hypergeometric_analyticAt (p:=q v) (by
    change ‖1-profileAbelParameter v‖<1
    rw [Real.norm_of_nonneg (by linarith [hpm.2])]
    linarith [hpm.1])
  exact ((spatialAbel_sqrt_analyticAt hv.1).mul ((hF.comp (f:=p) hp).pow 2)).mul
    ((hG.comp (f:=q) hq).pow 2)

private theorem spatialAbelPhi_derivativeExtension :
    ∃ g : ℝ → ℝ, EqOn g profileAbelPhi (Icc (0:ℝ) 1) ∧
      ∀ v∈Ioc (0:ℝ) 1, AnalyticAt ℝ g v := by
  obtain ⟨g,_,he,hA⟩ := spatialAbelPhi_analyticWithinAt_one.exists_analyticAt
  refine ⟨g,(fun _ hv => (he (mem_insert_of_mem 1 hv)).symm),?_⟩
  intro v hv
  rcases hv.2.eq_or_lt with rfl | hu
  · exact hA
  · have hi : v∈Ioo (0:ℝ) 1 := ⟨hv.1,hu⟩
    apply (spatialAbelPhi_analyticAt hi).congr
    filter_upwards [isOpen_Ioo.mem_nhds hi] with u hu'
    exact he (mem_insert_of_mem 1 (Ioo_subset_Icc_self hu'))

private theorem spatialAbelPhi_derivativeExtension_eq {g : ℝ → ℝ}
    (he : EqOn g profileAbelPhi (Icc (0:ℝ) 1)) (n : ℕ)
    {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    iteratedDeriv n g v = iteratedDeriv n profileAbelPhi v := by
  have hEq : g =ᶠ[𝓝 v] profileAbelPhi :=
    (isOpen_Ioo.eventually_mem hv).mono fun u hu => he (Ioo_subset_Icc_self hu)
  exact (hEq.iteratedDeriv n).self_of_nhds

theorem spatialAbelPhi_iteratedDeriv_power_bound (n : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ v∈Ioo (0:ℝ) 1,
      ‖iteratedDeriv n profileAbelPhi v‖ ≤ B*v^((1/3:ℝ)-(n:ℝ)) := by
  obtain ⟨g,hEq,hA⟩ := spatialAbelPhi_derivativeExtension
  let β := (n:ℝ)-1/3
  let T (v : ℝ) := if v=0 then 0 else v^β*iteratedDeriv n g v
  have hT0 : T 0 = 0 := by simp [T]
  have hT : ContinuousOn T (Icc (0:ℝ) 1) := by
    intro v hv
    rcases hv.1.eq_or_lt with hV | hV
    · subst v
      have he : Icc (0:ℝ) 1 = insert 0 (Ioc 0 1) := by
        ext x
        constructor
        · intro hx
          rcases hx.1.eq_or_lt with rfl| hx'
          · exact mem_insert _ _
          · exact mem_insert_of_mem _ (show x ∈ Ioc (0:ℝ) 1 from ⟨hx',hx.2⟩)
        · intro hx
          rcases mem_insert_iff.1 hx with rfl | hx'
          · norm_num
          · exact ⟨hx'.1.le,hx'.2⟩
      rw [he,continuousWithinAt_insert_self]
      change Tendsto T (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 (T 0))
      rw [hT0]
      have h0 := spatialAbelPhi_iteratedDeriv_scaled_tendsto_zero n (δ:=1/3) (by norm_num)
      refine (h0.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with u hu hu'
      have hi : u∈Ioo (0:ℝ) 1 := ⟨hu.1,hu'⟩
      unfold T
      rw [ite_eq_right hu.1.ne',(spatialAbelPhi_derivativeExtension_eq hEq n hi)]
    · apply ContinuousAt.continuousWithinAt
      have hg : ContinuousAt (iteratedDeriv n g) v := by
        rw [iteratedDeriv_eq_iterate]
        exact ((hA v ⟨hV,hv.2⟩).iterated_deriv n).continuousAt
      have hr : ContinuousAt (fun x : ℝ => x^β) v :=
        continuousAt_id.rpow_const (Or.inl hV.ne')
      apply (hr.mul hg).congr
      filter_upwards [Ioi_mem_nhds hV] with u hu
      simp only [T,Pi.mul_apply,ite_eq_right (show 0 < u from hu).ne']
  obtain ⟨B,hB⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1
    (isCompact_Icc.image_of_continuousOn hT).isBounded
  have hB0 : 0 ≤ B := by
    have he := hB (mem_image_of_mem T (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩))
    simpa only [Metric.mem_closedBall,hT0,dist_self] using he
  refine ⟨B,hB0,?_⟩
  intro v hv
  have h := hB (mem_image_of_mem T (Ioo_subset_Icc_self hv))
  rw [Metric.mem_closedBall,dist_zero_right] at h
  dsimp only [T] at h
  rw [ite_eq_right hv.1.ne',
    spatialAbelPhi_derivativeExtension_eq hEq n hv,
    norm_mul,Real.norm_of_nonneg (rpow_nonneg hv.1.le _)] at h
  have hp : 0 < v^β := rpow_pos_of_pos hv.1 _
  calc
    _ ≤ B/v^β := (le_div_iff₀ hp).2 (by linarith only [h])
    _ = _ := by
      rw [div_eq_mul_inv,← rpow_neg hv.1.le]
      rw [show -β=(1/3:ℝ)-(n:ℝ) by unfold β; ring]

end
end PersymmetricExtremals.Chains.SineContinuum
