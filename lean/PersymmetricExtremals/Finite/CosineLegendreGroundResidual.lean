import PersymmetricExtremals.Finite.CosineLegendreCellMidpoint

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem cosineLeakage_eq (β : ℝ) (n : ℕ) :
    cosineLeakage β n = 2*sin (legendreStep β n/4)^2 := by
  unfold cosineLeakage
  rw [show legendreStep β n/2=2*(legendreStep β n/4) by ring]
  linarith only [sin_sq_eq_half_sub (legendreStep β n/4)]

theorem legendreGroundResidual_interior (hβ : -1 < β) (i m : Fin (n+1))
    (hm₀ : 0 < m.val) (hmₙ : m.val < n) :
    let h := legendreStep β n
    let z := legendreNode β n m
    let t := legendreNode β n i
    sin (legendreShift β*h)*|legendreGroundResidual hβ i m| ≤
      h^4*(|kernel z t|+legendreCellSecondMax β n i m)+h^3*(if m=i then 1 else 0) := by
  dsimp only
  let h := legendreStep β n
  let e := cosineLeakage β n
  let s₀ := sin (legendreShift β*h)
  let z := legendreNode β n m
  let t := legendreNode β n i
  let M := legendreCellSecondMax β n i m
  let d : ℝ := if m=i then 1 else 0
  let I := ∫ s in legendreCell β n m, sin s*kernel s t
  have hd : 0 ≤ d := by dsimp [d]; split <;> norm_num
  have hM : 0 ≤ M := by
    change 0 ≤ legendreCellSecondMax β n i m
    rcases (legendreCellSecondMax_spec hβ i m hm₀ hmₙ).1 with ⟨s,_,hs⟩ | ⟨s,_,hs⟩
    · rw [← hs]; exact abs_nonneg _
    · rw [← hs]; exact abs_nonneg _
  have hh : 0 < h := legendreStep_pos hβ n
  have hs₀ : 0 < s₀ := by
    have hs := legendreNode_mem hβ (0 : Fin (n+1))
    rw [show legendreNode β n (0 : Fin (n+1)) = legendreShift β*h by simp [legendreNode,h]] at hs
    exact sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have he : s₀*legendreGroundResidual hβ i m =
      (e-h^2/8)*(sin z*kernel z t) - (h/8)*(I-h*(sin z*kernel z t)) := by
    rw [legendreGroundResidual,legendreGroundConductance_eq hβ,legendreGroundFlow_setIntegral hβ,
      half_ground_square (betaRight_pos hβ)]
    change s₀*((e*(sin z/s₀))*kernel z t - (h/(2*s₀))*((1/4)*I)) = _
    field_simp [hs₀.ne']
    ring
  have he₀ : |e-h^2/8| ≤ h^4/384 := (cosineLeakage_bounds hβ n).2.2
  have he₁ : |I-h*(sin z*kernel z t)| ≤ h^3*M/24+h^2*d/8 :=
    legendreCell_midpoint_error hβ i m hm₀ hmₙ
  have hs : |sin z*kernel z t| ≤ |kernel z t| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_sin_le_one z) (abs_nonneg (kernel z t))
  change s₀*|legendreGroundResidual hβ i m| ≤ h^4*(|kernel z t|+M)+h^3*d
  rw [← abs_of_pos hs₀,← abs_mul,he]
  calc
    _ ≤ |(e-h^2/8)*(sin z*kernel z t)|+|(h/8)*(I-h*(sin z*kernel z t))| :=
      abs_sub _ _
    _ ≤ (h^4/384)*|kernel z t|+(h/8)*(h^3*M/24+h^2*d/8) := by
      rw [abs_mul (e-h^2/8) (sin z*kernel z t),abs_mul (h/8) (I-h*(sin z*kernel z t)),
        abs_of_nonneg (show 0 ≤ h/8 by positivity)]
      exact add_le_add (mul_le_mul he₀ hs (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left he₁ (by positivity))
    _ ≤ _ := by
      have h₁ : 0 ≤ h^4*|kernel z t| := by positivity
      have h₂ : 0 ≤ h^4*M := by positivity
      have h₃ : 0 ≤ h^3*d := by positivity
      nlinarith only [h₁,h₂,h₃]

end
end PersymmetricExtremals.Finite.CosineModel
