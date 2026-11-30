import PersymmetricExtremals.Finite.CosineLegendreProfileIntegration
import PersymmetricExtremals.Finite.CosineLegendreBoundaryMass

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory Filter
open Chains.SineContinuum Chains.SineContinuum.LegendreForm
open scoped Topology
noncomputable section

private theorem hasDerivAt_log_weight {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x => x*legendreLog x) (log (π/s)) s := by
  have h := (hasDerivAt_id s).mul ((hasDerivAt_const s (1+log π)).sub (hasDerivAt_log hs.ne'))
  have hd : HasDerivAt (fun x : ℝ => x*(1+log π-log x)) (log (π/s)) s := by
    convert h using 1
    · funext x
      rfl
    · change log (π/s)=1*(1+log π-log s)+s*(0-s⁻¹)
      rw [log_div pi_ne_zero hs.ne',one_mul,zero_sub,mul_neg,mul_inv_cancel₀ hs.ne']
      ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with x hx
  change x*(1+log (π/x))=x*(1+log π-log x)
  rw [log_div pi_ne_zero (mem_Ioi.mp hx).ne']
  ring

private theorem log_weight_mono : MonotoneOn (fun s => s*legendreLog s) (Ioc (0:ℝ) π) := by
  have hd (s : ℝ) (hs : s ∈ Ioc (0:ℝ) π) :=
    hasDerivAt_log_weight hs.1
  refine monotoneOn_of_deriv_nonneg (convex_Ioc (𝕜 := ℝ) 0 π)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) ?_ ?_
  · intro s hs
    exact (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs' : s ∈ Ioc (0:ℝ) π := interior_subset hs
    rw [(hd s hs').deriv]
    exact log_nonneg ((one_le_div hs'.1).mpr hs'.2)

theorem legendreProfile_endpoints {β : ℝ} (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n →
      let h := legendreStep β n
      let a := (legendreShift β+1/2)*h
      (legendreProfile β n 0)^2 ≤ C*h^2*(log ((n:ℝ)+1))^2 ∧
      (legendreProfile β n (Fin.last n))^2 ≤ C*h^2*(log ((n:ℝ)+1))^2 ∧
      (∫ s in 0..a, (angularDensity s)^2) ≤ C*h^3*(log ((n:ℝ)+1))^2 ∧
      (∫ s in (π-a)..π, (angularDensity s)^2) ≤ C*h^3*(log ((n:ℝ)+1))^2 := by
  obtain ⟨D,hD,hD'⟩ := legendreLog_node_bound hβ
  obtain ⟨_,_,hB⟩ := angularDensity_bounds
  let v := legendreShift β+1/2
  let C := 4*v^2*D^2+4*v^3*D^2
  have hv : 0 < v := by dsimp [v]; linarith only [legendreShift_pos hβ]
  have hC₁ : 4*v^2*D^2 ≤ C := by dsimp [C]; apply le_add_of_nonneg_right; positivity
  have hC₂ : 4*v^3*D^2 ≤ C := by dsimp [C]; apply le_add_of_nonneg_left; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n hn
  dsimp only
  let h := legendreStep β n
  let a := v*h
  let z := legendreNode β n (0 : Fin (n+1))
  let K := log ((n:ℝ)+1)
  let F (s : ℝ) := (angularDensity s)^2
  have hh := legendreStep_pos hβ n
  have ha : 0 < a := mul_pos hv hh
  have hz := legendreNode_mem hβ (0 : Fin (n+1))
  have hza : z ≤ a := by
    dsimp [z,a,v,legendreNode]
    exact mul_le_mul_of_nonneg_right (by linarith) hh.le
  have hπ : a ≤ π/2 := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h₁ := mul_le_mul_of_nonneg_right (show 2*v ≤ (n:ℝ)+2*legendreShift β by
      dsimp [v]; linarith only [hn']) hh.le
    rw [legendreStep_mul hβ n] at h₁
    dsimp only [a]
    nlinarith only [h₁]
  have ha' : a ≤ π := by linarith only [hπ,pi_pos]
  have hK : 0 ≤ K := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have haLog : legendreLog a ≤ D*K :=
    (legendreLog_antitoneOn hz.1 ha hza).trans (hD' n hn 0)
  have hAl (s : ℝ) (hs : s ∈ Icc 0 a) : F s ≤ (2*a*(D*K))^2 := by
    rcases eq_or_lt_of_le hs.1 with h₀ | h₀
    · simp [← h₀,F,angularDensity]
      exact sq_nonneg _
    have hp := (hB s ⟨h₀,hs.2.trans hπ⟩).1
    have hp' := log_weight_mono ⟨h₀,hs.2.trans ha'⟩ ⟨ha,ha'⟩ hs.2
    have hp₂ : |angularDensity s| ≤ 2*a*(D*K) := by
      calc
        _ ≤ 2*s*legendreLog s := hp
        _ ≤ 2*(a*legendreLog a) := by linarith only [hp']
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left haLog (show 0 ≤ 2*a by positivity)
          nlinarith only [h]
    rw [show F s = |angularDensity s|^2 from (sq_abs _).symm]
    exact pow_le_pow_left₀ (abs_nonneg _) hp₂ 2
  have he : legendreProfile β n (0 : Fin (n+1))=angularDensity z := by
    change sineDensity (z/π)=angularDensity z
    rw [sineDensity_eq_angularDensity ⟨div_pos hz.1 pi_pos,(div_lt_one pi_pos).mpr hz.2⟩,
      show π*(z/π)=z by field_simp [pi_ne_zero]]
  have hr : legendreProfile β n (Fin.last n)= legendreProfile β n (0 : Fin (n+1)) := by
    rw [← Fin.rev_zero,legendreProfile_rev hβ]
  have hi : IntervalIntegrable F volume 0 a :=
    (angularDensity_sq_continuousOn.mono (Icc_subset_Icc_right ha')).intervalIntegrable_of_Icc ha.le
  have hm : (∫ s in 0..a, F s) ≤ a*((2*a*(D*K))^2) := by
    have H := intervalIntegral.integral_mono_on ha.le hi
      (intervalIntegrable_const (c := (2*a*(D*K))^2)) hAl
    rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
  have hsym : (∫ s in (π-a)..π, F s) = ∫ s in 0..a, F s := by
    have H := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := a) F π
    have eq : (fun s => F (π-s)) = F := funext (fun s =>
      congrArg (fun x : ℝ => x^2) (angularDensity_reflect s))
    rw [eq,sub_zero] at H
    exact H.symm
  have hval : (legendreProfile β n (0 : Fin (n+1)))^2 ≤ C*h^2*K^2 := by
    rw [he]
    calc
      _ ≤ (2*a*(D*K))^2 := hAl z ⟨hz.1.le,hza⟩
      _ = (4*v^2*D^2)*(h^2*K^2) := by dsimp only [a]; ring
      _ ≤ C*(h^2*K^2) := mul_le_mul_of_nonneg_right hC₁ (by positivity)
      _ = _ := by ring
  have hmass : (∫ s in 0..a, F s) ≤ C*h^3*K^2 := by
    calc
      _ ≤ a*(2*a*(D*K))^2 := hm
      _ = (4*v^3*D^2)*(h^3*K^2) := by dsimp only [a]; ring
      _ ≤ C*(h^3*K^2) := mul_le_mul_of_nonneg_right hC₂ (by positivity)
      _ = _ := by ring
  refine ⟨hval,?_,hmass,?_⟩
  · rw [hr]
    exact hval
  · rw [hsym]
    exact hmass

end
end PersymmetricExtremals.Finite.CosineModel
