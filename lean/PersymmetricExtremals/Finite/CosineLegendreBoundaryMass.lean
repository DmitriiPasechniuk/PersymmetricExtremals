import PersymmetricExtremals.Finite.CosineLegendreProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory
noncomputable section

variable {β : ℝ} {n : ℕ}

def cosineLeakage (β : ℝ) (n : ℕ) : ℝ := 1 - cos (legendreStep β n/2)

theorem legendreGroundConductance_eq (hβ : -1 < β) (m : Fin (n+1)) :
    groundConductance (betaModel hβ n) (betaGround hβ n) m =
      cosineLeakage β n * (betaGround hβ n m)^2 := by
  unfold groundConductance cosineLeakage
  rw [model_topEigenvalue (by norm_num) (betaRight_pos hβ), topNode]
  unfold legendreStep
  rw [show (1/2:ℝ)*step n (1/2) (betaRight β) =
    step n (1/2) (betaRight β)/2 by ring]

theorem cosineLeakage_bounds (hβ : -1 < β) (n : ℕ) :
    let h := legendreStep β n
    h^2/(2*π^2) ≤ cosineLeakage β n ∧ cosineLeakage β n ≤ h^2/8 ∧
    |cosineLeakage β n-h^2/8| ≤ h^4/384 := by
  dsimp only
  let h := legendreStep β n
  let x := h/4
  have hh : 0 < h := legendreStep_pos hβ n
  have hv : (3/8:ℝ) ≤ legendreShift β := by
    unfold legendreShift center betaRight
    linarith only [hβ]
  have hπ : h ≤ 4*π/3 := by
    have hn : (3/4:ℝ) ≤ (n:ℝ)+2*legendreShift β := by
      linarith only [hv,Nat.cast_nonneg (α := ℝ) n]
    have he := mul_le_mul_of_nonneg_right hn hh.le
    rw [legendreStep_mul hβ n] at he
    linarith only [he]
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ π/2 := by dsimp [x]; linarith only [hπ,pi_pos]
  have hs₀ := sin_nonneg_of_nonneg_of_le_pi hx (by linarith only [hx',pi_pos])
  have hs₁ := sin_le hx
  have hs₂ := mul_le_sin hx hx'
  have he : cosineLeakage β n = 2*sin x ^ 2 := by
    have h := sin_sq_eq_half_sub x
    unfold cosineLeakage
    have hx₂ : 2*x=legendreStep β n/2 := by dsimp [x,h]; ring
    rw [← hx₂]
    linarith only [h]
  rw [he]
  have hUpper : 2*sin x^2 ≤ h^2/8 := by
    have H := pow_le_pow_left₀ hs₀ hs₁ 2
    rw [show h^2/8=2*x^2 by dsimp [x]; ring]
    exact mul_le_mul_of_nonneg_left H (by norm_num)
  refine ⟨?_,hUpper,?_⟩
  · have hp : (h/(2*π))^2 ≤ sin x^2 := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ = 2/π*x := by dsimp [x]; ring
        _ ≤ _ := hs₂
    have e : h^2/(2*π^2)=2*(h/(2*π))^2 := by ring
    exact e.le.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  · rw [abs_of_nonpos (sub_nonpos.mpr hUpper)]
    have hs := sin_ge_sub_cube hx
    have he₁ : x-sin x ≤ x^3/6 := by linarith only [hs]
    have he₂ : x+sin x ≤ 2*x := by linarith only [hs₁]
    have hbound := mul_le_mul he₁ he₂ (add_nonneg hx hs₀) (by positivity)
    have hcalc : -(2*sin x^2-h^2/8) = 2*((x-sin x)*(x+sin x)) := by dsimp [x]; ring
    rw [hcalc]
    calc
      _ ≤ 2*((x^3/6)*(2*x)) := mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = _ := by dsimp [x]; ring

theorem endpointCell_eq (hβ : -1 < β) (hn : 0 < n) :
    let a := (legendreShift β+1/2)*legendreStep β n
    legendreCell β n (0 : Fin (n+1)) = Icc 0 a ∧
    legendreCell β n (Fin.last n) = Icc (π-a) π := by
  dsimp only
  constructor
  · unfold legendreCell
    simp only [Fin.val_zero,zero_add]
    unfold legendreBoundary
    rw [ite_eq_left rfl,ite_eq_right (by norm_num),ite_eq_left (show 1 ≤ n from hn)]
    push_cast
    congr 1
    ring
  · unfold legendreCell
    simp only [Fin.val_last]
    rw [legendreBoundary,ite_eq_right hn.ne',ite_eq_left le_rfl,legendreBoundary,
      ite_eq_right (by omega),ite_eq_right (by omega),← legendreStep_mul hβ n]
    congr 1
    ring

theorem endpointCell_sine_mass {n : ℕ} (hβ : -1 < β) (hn : 0 < n) :
    let a := (legendreShift β+1/2)*legendreStep β n
    (∫ s in legendreCell β n (0 : Fin (n+1)), sin s) = 1-cos a ∧
    (∫ s in legendreCell β n (Fin.last n), sin s) = 1-cos a ∧
    1-cos a ≤ a^2/2 := by
  dsimp only
  let a := (legendreShift β+1/2)*legendreStep β n
  have ha : 0 ≤ a := mul_nonneg (by linarith [legendreShift_pos hβ]) (legendreStep_pos hβ n).le
  have he (u w : ℝ) (huw : u ≤ w) :
      (∫ s in Icc u w, sin s) = cos u - cos w := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huw, integral_sin]
  obtain ⟨h₀,h₁⟩ := endpointCell_eq hβ hn
  rw [h₀,h₁,he 0 a ha,he (π-a) π (sub_le_self _ ha),cos_zero,cos_pi,cos_pi_sub]
  refine ⟨rfl,by ring,?_⟩
  change 1-cos a ≤ a^2/2
  linarith only [one_sub_sq_div_two_le_cos (x := a)]

theorem endpointGround_sq_one (hβ : -1 < β) (n : ℕ) :
    (betaGround hβ n (0 : Fin (n+1)))^2=1 ∧
      (betaGround hβ n (Fin.last n))^2=1 := by
  have h₀ : legendreNode β n (0 : Fin (n+1)) = legendreShift β*legendreStep β n := by
    simp [legendreNode]
  have hs : 0 < sin (legendreShift β*legendreStep β n) := by
    obtain ⟨h,h'⟩ := legendreNode_mem hβ (0 : Fin (n+1))
    rw [h₀] at h h'
    exact sin_pos_of_pos_of_lt_pi h h'
  have he (m : Fin (n+1)) : (betaGround hβ n m)^2 =
      sin (legendreNode β n m)/sin (legendreShift β*legendreStep β n) :=
    half_ground_square (betaRight_pos hβ) m
  constructor
  · rw [he,h₀,div_self hs.ne']
  · rw [he,← Fin.rev_zero,legendreNode_rev hβ,h₀,sin_pi_sub,div_self hs.ne']

theorem interiorCell_sine_mass (hβ : -1 < β) (m : Fin (n+1))
    (hm₀ : 0 < m.val) (hmₙ : m.val < n) :
    (∫ s in legendreCell β n m, sin s) =
      2*sin (legendreNode β n m)*sin (legendreStep β n/2) := by
  let a := legendreBoundary β n m.val
  let b := legendreBoundary β n (m.val+1)
  let z := legendreNode β n m
  let h := legendreStep β n
  obtain ⟨hlab,hmid⟩ := legendreCell_center_length m hm₀ hmₙ
  change b-a=h at hlab
  change (b+a)/2=z at hmid
  have ha : a=z-h/2 := by linarith only [hlab,hmid]
  have hb : b=z+h/2 := by linarith only [hlab,hmid]
  have hab : a ≤ b := by linarith only [hlab,legendreStep_pos hβ n]
  change (∫ s in Icc a b, sin s) = 2*sin z*sin (h/2)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,integral_sin,
    ha,hb,cos_sub,cos_add]
  ring

end
end PersymmetricExtremals.Finite.CosineModel
