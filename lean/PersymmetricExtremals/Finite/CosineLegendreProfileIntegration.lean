import PersymmetricExtremals.Finite.CosineLegendreProfileCells
import PersymmetricExtremals.Chains.SineContinuum.ProfileEnergy

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory Filter
open Chains.SineContinuum Chains.SineContinuum.LegendreForm
open scoped Topology
noncomputable section

private theorem angularDensity_sq_le_linear {s : ℝ} (hs : s ∈ Icc (0:ℝ) (π/2)) :
    (angularDensity s)^2 ≤ 64*π*s := by
  rcases eq_or_lt_of_le hs.1 with h₀ | h₀
  · simp [← h₀,angularDensity]
  obtain ⟨C,_,hC⟩ := angularDensity_bounds
  have hs' : s ≤ π := by linarith only [hs.2,pi_pos]
  have hP := (hC s ⟨h₀,hs.2⟩).1
  have hL := legendreLog_sq_le_sqrt h₀ hs'
  have hd : s*sqrt (π/s) ≤ π := by
    apply (sq_le_sq₀ (by positivity) pi_pos.le).mp
    rw [mul_pow,sq_sqrt (div_nonneg pi_pos.le h₀.le)]
    have h : s^2*(π/s)=π*s := by field_simp [h₀.ne']
    rw [h,pow_two]
    exact mul_le_mul_of_nonneg_left hs' pi_pos.le
  calc
    _ = |angularDensity s|^2 := (sq_abs _).symm
    _ ≤ (2*s*legendreLog s)^2 := pow_le_pow_left₀ (abs_nonneg _) hP 2
    _ = (4*s^2)*(legendreLog s)^2 := by ring
    _ ≤ (4*s^2)*(16*sqrt (π/s)) := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = (64*s)*(s*sqrt (π/s)) := by ring
    _ ≤ (64*s)*π := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

theorem angularDensity_sq_continuousOn : ContinuousOn (fun s => (angularDensity s)^2) (Icc (0:ℝ) π) := by
  intro s hs
  by_cases h₀ : s=0
  · subst s
    have hc : Continuous (fun x : ℝ => 64*π*x) := by fun_prop
    have h : Tendsto (fun x : ℝ => 64*π*x) (𝓝[Icc (0:ℝ) π] 0) (𝓝 (0:ℝ)) := by
      simpa only [mul_zero] using
        (hc.continuousWithinAt : ContinuousWithinAt _ (Icc (0:ℝ) π) 0).tendsto
    have hbound : ∀ᶠ x in 𝓝[Icc (0:ℝ) π] 0, (angularDensity x)^2 ≤ 64*π*x := by
      have hm : Iio (π/2) ∈ 𝓝[Icc (0:ℝ) π] 0 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
      filter_upwards [self_mem_nhdsWithin,hm] with x hx hy
      exact angularDensity_sq_le_linear ⟨hx.1,hy.le⟩
    have H := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun x => sq_nonneg (angularDensity x)) hbound
    simpa only [ContinuousWithinAt,angularDensity,sin_zero,zero_mul,zero_pow (by decide : 2 ≠ 0)]
      using H
  by_cases hπ : s=π
  · subst s
    have hc : Continuous fun x : ℝ => 64*π*(π-x) := by fun_prop
    have h : Tendsto (fun x : ℝ => 64*π*(π-x)) (𝓝[Icc (0:ℝ) π] π) (𝓝 (0:ℝ)) := by
      simpa only [sub_self,mul_zero] using
        (hc.continuousWithinAt : ContinuousWithinAt _ (Icc (0:ℝ) π) π).tendsto
    have hbound : ∀ᶠ x in 𝓝[Icc (0:ℝ) π] π, (angularDensity x)^2 ≤ 64*π*(π-x) := by
      have hm : Ioi (π/2) ∈ 𝓝[Icc (0:ℝ) π] π :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith only [pi_pos]))
      filter_upwards [self_mem_nhdsWithin,hm] with x hx hy
      rw [← angularDensity_reflect x]
      exact angularDensity_sq_le_linear ⟨sub_nonneg.mpr hx.2,by linarith only [mem_Ioi.mp hy]⟩
    have H := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun x => sq_nonneg (angularDensity x)) hbound
    simpa only [ContinuousWithinAt,angularDensity,sin_pi,zero_mul,zero_pow (by decide : 2 ≠ 0)]
      using H
  have hs' : s ∈ Ioo (0:ℝ) π := ⟨lt_of_le_of_ne hs.1 (fun he => h₀ he.symm),lt_of_le_of_ne hs.2 hπ⟩
  have h := angularDensity_contDiffOn_three.contDiffAt (isOpen_Ioo.mem_nhds hs')
  exact (h.continuousAt.pow 2).continuousWithinAt

theorem angularDensity_sq_integral :
    (∫ s in (0:ℝ)..π, (angularDensity s)^2) = π*cSin := by
  have h : (∫ s in (0:ℝ)..1, (angularDensity (π*s))^2)=cSin := by
    rw [← sineDensity_square_integral]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro s hs
    change (angularDensity (π*s))^2=sineDensity s^2
    rw [sineDensity_eq_angularDensity hs]
  have H := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun s => (angularDensity s)^2) π
  rw [mul_zero,mul_one,smul_eq_mul,h] at H
  exact H.symm

end
end PersymmetricExtremals.Finite.CosineModel
