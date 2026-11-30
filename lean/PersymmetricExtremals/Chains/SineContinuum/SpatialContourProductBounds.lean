import PersymmetricExtremals.Chains.SineContinuum.SpatialContourPhiBounds
import PersymmetricExtremals.Chains.SineContinuum.SpatialContourIntegration
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

/-- The integrand `φ² dZ_n/dθ` on the closed angular strip. -/
def spatialContourIntegrand (n : ℕ) (θ : ℂ) : ℂ :=
  spatialContourPhi θ^2*spatialContourZDerivative n θ

private theorem tendsto_square_log_four :
    Tendsto (fun x : ℝ => x^2*(1+|Real.log x|)^4) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hS : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hL : Tendsto (fun x : ℝ => Real.sqrt x*Real.log x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow,mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/2))
  have h := (hS.sub hL).pow 4
  simp only [sub_zero,zero_pow (by decide : (4:ℕ)≠0)] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with x hx
  have hs : Real.sqrt x^4=x^2 := by
    calc
      _ = (Real.sqrt x^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hx.1.le]
  rw [abs_of_nonpos (Real.log_nonpos hx.1.le hx.2.le),← hs]
  ring

private theorem contour_norm_tendsto_right {a : ℂ} (ha : a=0 ∨ a=(Real.pi:ℂ)) :
    Tendsto (fun θ : ℂ => ‖θ-a‖) (𝓝[spatialContourClosedStrip] a) (𝓝[>] (0:ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hc : Continuous (fun θ : ℂ => ‖θ-a‖) := by fun_prop
    simpa only [sub_self,norm_zero] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := spatialContourClosedStrip) (a := a))
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    rcases ha with rfl | rfl
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr hθ.2.2.1)
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr hθ.2.2.2)

theorem spatialContourIntegrand_corner_rate (n : ℕ) {a : ℂ}
    (ha : a=0 ∨ a=(Real.pi:ℂ)) :
    ∃ C>0, ∀ᶠ θ in 𝓝[spatialContourClosedStrip] a,
      ‖spatialContourIntegrand n θ‖≤C*‖θ-a‖^2*(1+|Real.log ‖θ-a‖|)^4 := by
  obtain ⟨C,hC,hF⟩ : ∃ C>0, ∀ᶠ θ in 𝓝[spatialContourClosedStrip] a,
      ‖spatialContourPhi θ‖≤C*‖θ-a‖*(1+|Real.log ‖θ-a‖|) := by
    rcases ha with rfl | rfl
    · simpa only [sub_zero] using spatialContourPhi_corner_zero
    · exact spatialContourPhi_corner_pi
  obtain ⟨D,hD,hZ⟩ : ∃ D>0, ∀ᶠ θ in 𝓝[spatialContourClosedStrip] a,
      ‖spatialContourZDerivative n θ‖≤D*(1+|Real.log ‖θ-a‖|)^2 := by
    rcases ha with rfl | rfl
    · obtain ⟨D,hD,hB⟩ := (spatialContourZDerivative_corner_zero n).exists_pos
      refine ⟨D,hD,hB.bound.mono fun θ h => ?_⟩
      simpa only [sub_zero,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (1+|Real.log ‖θ‖|))] using h
    · obtain ⟨D,hD,hB⟩ := (spatialContourZDerivative_corner_pi n).exists_pos
      refine ⟨D,hD,hB.bound.mono fun θ h => ?_⟩
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (1+|Real.log ‖θ-(Real.pi:ℂ)‖|))] using h
  refine ⟨C^2*D,by positivity,?_⟩
  filter_upwards [hF,hZ] with θ hFθ hZθ
  rw [spatialContourIntegrand,norm_mul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hFθ 2) hZθ
    (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
  ring

private theorem contourIntegrand_tendsto_corner (n : ℕ) {a : ℂ}
    (ha : a=0 ∨ a=(Real.pi:ℂ)) :
    Tendsto (spatialContourIntegrand n) (𝓝[spatialContourClosedStrip] a) (𝓝 0) := by
  obtain ⟨C,hC,hBound⟩ := spatialContourIntegrand_corner_rate n ha
  have hT := (tendsto_square_log_four.comp (contour_norm_tendsto_right ha)).const_mul C
  simp only [mul_zero,Function.comp_apply] at hT
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hT
  filter_upwards [hBound] with θ hθ
  simpa only [mul_assoc] using hθ

theorem spatialContourIntegrand_continuousOn (n : ℕ) :
    ContinuousOn (spatialContourIntegrand n) (Icc (0:ℝ) Real.pi ×ℂ Ici (0:ℝ)) := by
  let s := spatialContourClosedStrip
  have hs : Icc (0:ℝ) Real.pi ×ℂ Ici (0:ℝ) = insert 0 (insert (Real.pi:ℂ) s) := by
    ext θ
    rw [Complex.mem_reProdIm]
    constructor
    · intro h
      by_cases h₀ : θ=0
      · exact mem_insert_iff.mpr (Or.inl h₀)
      by_cases hπ : θ=(Real.pi:ℂ)
      · exact mem_insert_iff.mpr (Or.inr (mem_insert_iff.mpr (Or.inl hπ)))
      exact mem_insert_iff.mpr (Or.inr (mem_insert_iff.mpr (Or.inr ⟨h.1,h.2,h₀,hπ⟩)))
    · intro h
      rcases mem_insert_iff.mp h with rfl | h
      · simp [Real.pi_pos.le]
      rcases mem_insert_iff.mp h with rfl | h
      · simp [Real.pi_pos.le]
      exact ⟨h.1,h.2.1⟩
  have hc : ContinuousOn (spatialContourIntegrand n) s :=
    (spatialContourPhi_continuousOn.pow 2).mul (spatialContourZDerivative_continuousOn n)
  have h0 : spatialContourIntegrand n 0=0 := by
    simp [spatialContourIntegrand,spatialContourPhi]
  have hπ : spatialContourIntegrand n (Real.pi:ℂ)=0 := by
    simp [spatialContourIntegrand,spatialContourPhi,Complex.sin_pi]
  rw [hs]
  intro θ hθ
  rw [continuousWithinAt_insert,continuousWithinAt_insert]
  rcases mem_insert_iff.mp hθ with rfl | h
  · rw [ContinuousWithinAt,h0]
    exact contourIntegrand_tendsto_corner n (Or.inl rfl)
  rcases mem_insert_iff.mp h with rfl | h
  · rw [ContinuousWithinAt,hπ]
    exact contourIntegrand_tendsto_corner n (Or.inr rfl)
  exact hc θ h

theorem spatialContourIntegrand_analyticAt (n : ℕ) {θ : ℂ}
    (hθ : θ∈Ioo (0:ℝ) Real.pi ×ℂ Ioi (0:ℝ)) :
    AnalyticAt ℂ (spatialContourIntegrand n) θ := by
  have hS : θ∈spatialContourClosedStrip := by
    refine ⟨Ioo_subset_Icc_self hθ.1,hθ.2.le,?_ ,?_⟩
    · intro h
      rw [h] at hθ
      exact (lt_irrefl _ hθ.1.1)
    · intro h
      rw [h] at hθ
      exact (lt_irrefl _ hθ.1.2)
  exact (spatialContourPhi_analyticAt hθ).pow 2 |>.mul
    ((spatialContourZ_analyticOnNhd n θ hS).deriv)

theorem spatialContourIntegrand_top_bound (n : ℕ) :
    ∃ C>0, ∀ θ∈spatialContourClosedStrip, Real.log 32≤θ.im →
      ‖spatialContourIntegrand n θ‖≤C*(1+θ.im)^4*Real.exp (-((2*(n:ℝ)+1)*θ.im)) := by
  obtain ⟨A,hA,hF⟩ := spatialContourPhi_top_bound
  obtain ⟨B,hB,hZ⟩ := spatialContourZDerivative_top_bound n
  refine ⟨A^2*B,by positivity,?_⟩
  intro θ hθ hT
  have h₁ : Real.log 16≤θ.im :=
    (Real.log_le_log (by norm_num) (by norm_num : (16:ℝ)≤32)).trans hT
  rw [spatialContourIntegrand,norm_mul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hF θ hT) 2)
    (hZ θ hθ h₁) (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
