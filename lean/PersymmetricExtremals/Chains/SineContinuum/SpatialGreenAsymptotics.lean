import PersymmetricExtremals.Chains.SineContinuum.SpatialGreenEndpoints

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter Asymptotics
open scoped Topology Asymptotics

noncomputable section

/-- The limits at the left endpoint use the principal Green branch. -/
theorem spatialDirichletGreen_asymptotic_left {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    (spatialDirichletGreen s =O[𝓝[>] (0:ℝ)] fun p : ℝ => p) ∧
    (deriv (spatialDirichletGreen s) =O[𝓝[>] (0:ℝ)] fun _ : ℝ => (1:ℝ)) := by
  let C := π*hypergeometricF s*spatialDirichletLeft (1-s)
  have hA := spatialDirichletLeft_pos (reflect_mem hs)
  have hF {p : ℝ} (hp : p∈Ioo (0:ℝ) s) : hypergeometricF p≤hypergeometricF s :=
    hypergeometricF_strictMonoOn.monotoneOn ⟨hp.1.le,hp.2.trans hs.2⟩ ⟨hs.1.le,hs.2⟩ hp.2.le
  refine ⟨IsBigO.of_bound C ?_,IsBigO.of_bound C ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hs.1] with p hp
    have hp' : p∈Ioo (0:ℝ) 1 := ⟨hp.1,hp.2.trans hs.2⟩
    have h₁ := spatialDirichletLeft_pos hp'
    have he : spatialDirichletGreen s p=4*π*spatialDirichletLeft p*spatialDirichletLeft (1-s) := by
      rw [spatialDirichletGreen,min_eq_right hp.2.le,max_eq_left hp.2.le]
    have hB := mul_le_mul_of_nonneg_left (spatialDirichletLeft_le hp')
      (show 0≤4*π*spatialDirichletLeft (1-s) by positivity)
    have hD := mul_le_mul_of_nonneg_left (hF hp)
      (show 0≤π*p*spatialDirichletLeft (1-s) by have := hp.1; positivity)
    rw [he,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hp.1.le]
    dsimp only [C]
    nlinarith only [hB,hD]
  · filter_upwards [Ioo_mem_nhdsGT hs.1] with p hp
    have hF₀ := hypergeometricF_pos (Ioo_subset_Ico_self ⟨hp.1,hp.2.trans hs.2⟩)
    rw [(spatialDirichletGreen_hasDerivAt_left hp hs).deriv,Real.norm_of_nonneg (by positivity),norm_one,mul_one]
    unfold C
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF hp) pi_pos.le) hA.le

theorem spatialDirichletGreen_asymptotic_right {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    (spatialDirichletGreen s =O[𝓝[<] (1:ℝ)] fun p : ℝ => 1-p) ∧
    (deriv (spatialDirichletGreen s) =O[𝓝[<] (1:ℝ)] fun _ : ℝ => (1:ℝ)) := by
  let C := π*spatialDirichletLeft s*hypergeometricF (1-s)
  have hA := spatialDirichletLeft_pos hs
  have hF {p : ℝ} (hp : p∈Ioo s 1) : hypergeometricF (1-p)≤hypergeometricF (1-s) :=
    hypergeometricF_strictMonoOn.monotoneOn
      (Ioo_subset_Ico_self (reflect_mem ⟨hs.1.trans hp.1,hp.2⟩)) (Ioo_subset_Ico_self (reflect_mem hs))
      (sub_le_sub_left hp.1.le _)
  refine ⟨IsBigO.of_bound C ?_,IsBigO.of_bound C ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hs.2] with p hp
    have hp' : p∈Ioo (0:ℝ) 1 := ⟨hs.1.trans hp.1,hp.2⟩
    have h₁ := spatialDirichletLeft_pos (reflect_mem hp')
    have he : spatialDirichletGreen s p=4*π*spatialDirichletLeft s*spatialDirichletLeft (1-p) := by
      rw [spatialDirichletGreen,min_eq_left hp.1.le,max_eq_right hp.1.le]
    have hB := mul_le_mul_of_nonneg_left (spatialDirichletLeft_le (reflect_mem hp'))
      (show 0≤4*π*spatialDirichletLeft s by positivity)
    have hD := mul_le_mul_of_nonneg_left (hF hp)
      (show 0≤π*spatialDirichletLeft s*(1-p) by have := sub_pos.mpr hp.2; positivity)
    rw [he,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (sub_nonneg.mpr hp.2.le)]
    dsimp only [C]
    nlinarith only [hB,hD]
  · filter_upwards [Ioo_mem_nhdsLT hs.2] with p hp
    have hF₀ := hypergeometricF_pos (Ioo_subset_Ico_self (reflect_mem ⟨hs.1.trans hp.1,hp.2⟩))
    rw [(spatialDirichletGreen_hasDerivAt_right hp hs).deriv,
      show -π*spatialDirichletLeft s*hypergeometricF (1-p)=-(π*spatialDirichletLeft s*hypergeometricF (1-p)) by ring,
      norm_neg,Real.norm_of_nonneg (by positivity),norm_one,mul_one]
    unfold C
    exact mul_le_mul_of_nonneg_left (hF hp) (by positivity)

private theorem spatialZOne_log_bound {p : ℝ} (hp : p∈Ioo (0:ℝ) (1/2)) (hlog : log p≤-1) :
    ‖spatialZOne p‖≤((π/4)*hypergeometricF (1/2)*(1+1/π))*‖sqrt p*|log p|‖ := by
  have hpm : p∈Ioo (0:ℝ) 1 := ⟨hp.1,hp.2.trans (by norm_num)⟩
  have hw : spatialWeight p≤sqrt p :=
    sqrt_le_sqrt (mul_le_of_le_one_right hp.1.le (sub_le_self 1 hp.1.le))
  have hFm := hypergeometricF_pos (by norm_num : (1/2:ℝ)∈Ico 0 1)
  have hF := hypergeometricF_pos (Ioo_subset_Ico_self hpm)
  have hR := hypergeometricF_pos (Ioo_subset_Ico_self (reflect_mem hpm))
  have hFle : hypergeometricF p≤hypergeometricF (1/2) :=
    hypergeometricF_strictMonoOn.monotoneOn (Ioo_subset_Ico_self hpm) (by norm_num) hp.2.le
  have hB := (LegendreForm.parameter_value_bounds (Ioo_subset_Ico_self (reflect_mem hpm))).2
  rw [sub_sub_cancel] at hB
  have hLog : hypergeometricF (1-p)≤(1+1/π)*|log p| := by
    refine hB.trans ?_
    rw [abs_of_nonpos (by linarith only [hlog])]
    linarith only [hlog]
  rw [Real.norm_of_nonneg (spatialZOne_nonneg hpm),Real.norm_of_nonneg (by positivity)]
  calc
    _ = π/4*(spatialWeight p*hypergeometricF p*hypergeometricF (1-p)) := by unfold spatialZOne; ring
    _ ≤ π/4*(sqrt p*hypergeometricF (1/2)*((1+1/π)*|log p|)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hw hFle hF.le (sqrt_nonneg _)) hLog hR.le (by positivity)) (by positivity)
    _ = _ := by ring

theorem spatialZOne_asymptotic_endpoints :
    (spatialZOne =O[𝓝[>] (0:ℝ)] fun p : ℝ => sqrt p*|log p|) ∧
    (spatialZOne =O[𝓝[<] (1:ℝ)] fun p : ℝ => sqrt (1-p)*|log (1-p)|) := by
  let C := (π/4)*hypergeometricF (1/2)*(1+1/π)
  refine ⟨IsBigO.of_bound C ?_,IsBigO.of_bound C ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2),
      tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1:ℝ))] with p hp hl
    exact spatialZOne_log_bound hp hl
  · have hR : Tendsto (fun p : ℝ => 1-p) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h : Continuous (fun p : ℝ => 1-p) := continuous_const.sub continuous_id
        simpa only [sub_self] using (h.continuousAt (x := (1:ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact sub_pos.mpr (show p<1 from hp)
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1/2:ℝ)<1),
      (tendsto_log_nhdsGT_zero.comp hR).eventually (eventually_le_atBot (-1:ℝ))] with p hp hl
    have h := spatialZOne_log_bound (p := 1-p) ⟨sub_pos.mpr hp.2,by linarith [hp.1]⟩ hl
    rwa [spatialZOne_reflect] at h

end
end PersymmetricExtremals.Chains.SineContinuum
