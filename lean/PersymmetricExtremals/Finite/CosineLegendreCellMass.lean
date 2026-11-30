import PersymmetricExtremals.Finite.CosineLegendreBoundaryMass
import PersymmetricExtremals.Finite.CosineLegendreVariational
import PersymmetricExtremals.Chains.SineContinuum.LegendreFormSmoothness

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory Filter
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

def legendreCellAbsMax (β : ℝ) (n : ℕ) (i m : Fin (n+1)) : ℝ :=
  sSup ((fun s => |kernel s (legendreNode β n i)|) '' legendreCell β n m)

theorem legendreCellAbsMax_spec (hβ : -1 < β) (i m : Fin (n+1)) :
    (∃ s ∈ legendreCell β n m, legendreCellAbsMax β n i m = |kernel s (legendreNode β n i)|) ∧
    ∀ s ∈ legendreCell β n m, |kernel s (legendreNode β n i)| ≤ legendreCellAbsMax β n i m := by
  let f (s : ℝ) := |kernel s (legendreNode β n i)|
  let A := legendreCell β n m
  have ht := legendreNode_mem hβ i
  have hb := legendreBoundary_outerBounds hβ m
  have hc : ContinuousOn f A :=
    ((kernel_continuousOn_closed ht).mono (fun _ hs => ⟨hb.1.trans hs.1,hs.2.trans hb.2⟩)).abs
  have hs : IsCompact (f '' A) := isCompact_Icc.image_of_continuousOn hc
  have hm := legendreBoundary_atNode hβ m m
  have hz : legendreNode β n m ∈ A := ⟨(hm.1.mpr le_rfl).le,(hm.2.mpr le_rfl).le⟩
  have hn : (f '' A).Nonempty := (show A.Nonempty from ⟨_,hz⟩).image _
  obtain ⟨s,hs',he⟩ := hs.sSup_mem hn
  exact ⟨⟨s,hs',he.symm⟩,fun _ hx => le_csSup hs.bddAbove (mem_image_of_mem _ hx)⟩

theorem legendreCell_node_mem (hβ : -1 < β) (m : Fin (n+1)) :
    legendreNode β n m ∈ legendreCell β n m :=
  ⟨((legendreBoundary_atNode hβ m m).1.mpr le_rfl).le,
    ((legendreBoundary_atNode hβ m m).2.mpr le_rfl).le⟩

theorem legendreCell_sine_integral_abs_le (hβ : -1 < β) (i m : Fin (n+1)) :
    let t := legendreNode β n i
    |∫ s in legendreCell β n m, sin s*kernel s t| ≤
      legendreCellAbsMax β n i m * (∫ s in legendreCell β n m, sin s) := by
  dsimp only
  let t := legendreNode β n i
  let M := legendreCellAbsMax β n i m
  let a := legendreBoundary β n m.val
  let b := legendreBoundary β n (m.val+1)
  let F (s : ℝ) := sin s*kernel s t
  have ho := legendreBoundary_outerBounds hβ m
  have hn := legendreBoundary_atNode hβ m m
  have hab : a ≤ b := (hn.1.mpr le_rfl).le.trans (hn.2.mpr le_rfl).le
  have hsub : Icc a b ⊆ Icc (0:ℝ) π := fun _ hs => ⟨ho.1.trans hs.1,hs.2.trans ho.2⟩
  have hF : ContinuousOn F (Icc a b) :=
    continuous_sin.continuousOn.mul ((kernel_continuousOn_closed (legendreNode_mem hβ i)).mono hsub)
  have hs : Continuous (fun s => M*sin s) := continuous_const.mul continuous_sin
  change |∫ s in Icc a b, F s| ≤ M*(∫ s in Icc a b, sin s)
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ s in a..b, |F s| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in a..b, M*sin s := by
      apply intervalIntegral.integral_mono_on hab (hF.abs.intervalIntegrable_of_Icc hab)
        (hs.intervalIntegrable a b)
      intro s hs
      have hsin := sin_nonneg_of_nonneg_of_le_pi (hsub hs).1 (hsub hs).2
      rw [show |F s|=|kernel s t| *sin s by
          dsimp only [F]
          rw [abs_mul,abs_of_nonneg hsin,mul_comm]]
      exact mul_le_mul_of_nonneg_right ((legendreCellAbsMax_spec hβ i m).2 s hs) hsin
    _ = _ := intervalIntegral.integral_const_mul M sin

theorem legendreScale_le (hβ : -1 < β) (n : ℕ) :
    legendreScale β n ≤ π/(4*legendreShift β) := by
  let h := legendreStep β n
  let v := legendreShift β
  have hh : 0 < h := legendreStep_pos hβ n
  have hv := legendreShift_pos hβ
  have hx : 0 < v*h := mul_pos hv hh
  have hx' : v*h ≤ π/2 := by
    have ht := legendreStep_mul hβ n
    change ((n:ℝ)+2*v)*h = π at ht
    have hh' := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh.le
    nlinarith only [ht,hh']
  have hs : 0 < sin (v*h) := sin_pos_of_pos_of_lt_pi hx (by linarith only [hx',pi_pos])
  have hs' := mul_le_sin hx.le hx'
  change h/(2*sin (v*h)) ≤ π/(4*v)
  have hD := div_le_div_of_nonneg_left hh.le
    (show 0 < 2*((2/π)*(v*h)) by positivity)
    (mul_le_mul_of_nonneg_left hs' (by norm_num : (0:ℝ) ≤ 2))
  refine hD.trans_eq ?_
  change h/(2*(2/π*(v*h)))=π/(4*v)
  field_simp [hh.ne',hv.ne',pi_ne_zero]
  ring

theorem endpointCell_sine_mass_le (hβ : -1 < β) (hn : 0 < n)
    {m : Fin (n+1)} (hm : m=0 ∨ m=Fin.last n) :
    (∫ s in legendreCell β n m, sin s) ≤
      ((legendreShift β+1/2)^2/2)*(legendreStep β n)^2 := by
  obtain ⟨h₀,h₁,h'⟩ := endpointCell_sine_mass hβ hn
  rcases hm with rfl | rfl
  · rw [h₀]
    refine h'.trans_eq ?_
    ring
  · rw [h₁]
    refine h'.trans_eq ?_
    ring

theorem legendreGroundResidual_endpoints (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ i m : Fin (n+1),
      (m=0 ∨ m=Fin.last n) →
      |legendreGroundResidual hβ i m| ≤ C*(legendreStep β n)^2*legendreCellAbsMax β n i m := by
  let v := legendreShift β
  let C := 1/8 + (π/(4*v))*(1/4)*((v+1/2)^2/2)
  have hv := legendreShift_pos hβ
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n hn i m hm
  let h := legendreStep β n
  let e := cosineLeakage β n
  let k := legendreScale β n
  let M := legendreCellAbsMax β n i m
  let t := legendreNode β n i
  let z := legendreNode β n m
  let I := ∫ s in legendreCell β n m, sin s*kernel s t
  have hk : 0 < k := legendreScale_pos hβ n
  have he : 0 ≤ e := (by positivity : 0 ≤ h^2/(2*π^2)).trans (cosineLeakage_bounds hβ n).1
  have hg : groundConductance (betaModel hβ n) (betaGround hβ n) m = e := by
    rw [legendreGroundConductance_eq]
    obtain ⟨h₀,h₁⟩ := endpointGround_sq_one hβ n
    rcases hm with rfl | rfl
    · rw [h₀,mul_one]
    · rw [h₁,mul_one]
  rw [legendreGroundResidual,hg,legendreGroundFlow_setIntegral hβ]
  change |e*kernel z t-k*((1/4)*I)| ≤ C*h^2*M
  have hM : |kernel z t| ≤ M := (legendreCellAbsMax_spec hβ i m).2 z (legendreCell_node_mem hβ m)
  have hM' : 0 ≤ M := (abs_nonneg _).trans hM
  have hmass := endpointCell_sine_mass_le hβ hn hm
  have hI : |I| ≤ M*(((v+1/2)^2/2)*h^2) :=
    (legendreCell_sine_integral_abs_le hβ i m).trans (mul_le_mul_of_nonneg_left hmass hM')
  calc
    _ ≤ |e*kernel z t|+|k*((1/4)*I)| := abs_sub _ _
    _ ≤ (h^2/8)*M+(π/(4*v))*((1/4)*(M*(((v+1/2)^2/2)*h^2))) := by
      rw [abs_mul,abs_of_nonneg he,abs_mul,abs_of_pos hk,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
      exact add_le_add
        (mul_le_mul (cosineLeakage_bounds hβ n).2.1 hM (abs_nonneg _) (by positivity))
        (mul_le_mul (legendreScale_le hβ n) (mul_le_mul_of_nonneg_left hI (by norm_num))
          (by positivity) (by positivity))
    _ = _ := by dsimp only [C]; ring

end
end PersymmetricExtremals.Finite.CosineModel
