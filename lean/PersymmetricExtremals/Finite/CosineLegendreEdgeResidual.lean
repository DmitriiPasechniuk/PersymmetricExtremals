import PersymmetricExtremals.Finite.CosineLegendreEdgeMidpoint

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem legendreEdge_conductance_gap (hβ : -1 < β) (m : Fin n) :
    let h := legendreStep β n
    let v := legendreShift β
    let z := sin (legendreEdge β n m)
    z/(2*sin (v*h)) - edgeConductance (betaModel hβ n) (betaGround hβ n) m =
      sin ((v-1/2)*h)^2/(2*sin (v*h)*z) := by
  dsimp only
  rw [half_conductance_sine_difference (betaRight_pos hβ)]
  let h := legendreStep β n
  let v := legendreShift β
  let s₀ := sin (v*h)
  let x := legendreEdge β n m
  let z := sin x
  let w := sin ((v-1/2)*h)^2
  change z/(2*s₀)-(z^2-w)/(2*s₀*z)=w/(2*s₀*z)
  have hs : s₀ ≠ 0 := by
    have h := legendreNode_mem hβ (0 : Fin (n+1))
    rw [show legendreNode β n (0 : Fin (n+1)) = v*legendreStep β n by simp [legendreNode,v]] at h
    exact (sin_pos_of_pos_of_lt_pi h.1 h.2).ne'
  have hx := legendreEdge_between hβ m
  have hz : z ≠ 0 := (sin_pos_of_pos_of_lt_pi
    ((legendreNode_mem hβ m.castSucc).1.trans hx.1)
    (hx.2.trans (legendreNode_mem hβ m.succ).2)).ne'
  field_simp [hs,hz]
  ring

theorem legendreEdgeResidual_bound (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n) :
    let h := legendreStep β n
    let v := legendreShift β
    let z := sin (legendreEdge β n m)
    2*sin (v*h)*|legendreEdgeResidual hβ i m| ≤
      (v-1/2)^2*h^3*legendreEdgeMaximum β n i m 1/z
        + (h^3/24)*z*legendreEdgeMaximum β n i m 3 := by
  dsimp only
  let h := legendreStep β n
  let v := legendreShift β
  let s₀ := sin (v*h)
  let x := legendreEdge β n m
  let z := sin x
  let τ := v-1/2
  let w := sin (τ*h)^2
  let d := legendreSample β n i m.succ-legendreSample β n i m.castSucc
  let D := deriv (fun x => kernel x (legendreNode β n i)) x
  let M₁ := legendreEdgeMaximum β n i m 1
  let M₃ := legendreEdgeMaximum β n i m 3
  have hh := legendreStep_pos hβ n
  have hs : 0 < s₀ := by
    have ha := legendreNode_mem hβ (0 : Fin (n+1))
    rw [show legendreNode β n (0 : Fin (n+1)) = v*h by simp [legendreNode,v,h]] at ha
    exact sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hx := legendreEdge_between hβ m
  have hz : 0 < z := sin_pos_of_pos_of_lt_pi
    ((legendreNode_mem hβ m.castSucc).1.trans hx.1)
    (hx.2.trans (legendreNode_mem hβ m.succ).2)
  have hc := legendreEdge_conductance_gap hβ m
  change z/(2*s₀) - edgeConductance (betaModel hβ n) (betaGround hβ n) m = w/(2*s₀*z) at hc
  have c : edgeConductance (betaModel hβ n) (betaGround hβ n) m = z/(2*s₀) - w/(2*s₀*z) :=
    by linarith only [hc]
  have hform : (2*s₀)*legendreEdgeResidual hβ i m = z*(d-h*D)-(w/z)*d := by
    rw [legendreEdgeResidual_eq hβ i m,c]
    change (2*s₀)*((z/(2*s₀)-w/(2*s₀*z))*d-(h/(2*s₀))*z*D)=_
    field_simp [hs.ne',hz.ne']
    ring
  have hw : w ≤ τ^2*h^2 := by
    calc
      w ≤ (τ*h)^2 := sin_sq_le_sq
      _ = _ := by ring
  have hD := legendreEdge_midpoint_delta_bound hβ i m
  have hd := legendreEdge_delta_bound hβ i m
  have hs₂ : 0 < 2*s₀ := by positivity
  change (2*s₀)*|legendreEdgeResidual hβ i m| ≤ τ^2*h^3*M₁/z+(h^3/24)*z*M₃
  rw [← abs_of_pos hs₂,← abs_mul,hform]
  calc
    _ ≤ |z*(d-h*D)|+|(w/z)*d| := abs_sub _ _
    _ ≤ z*(h^3*M₃/24)+(τ^2*h^2/z)*(h*M₁) := by
      rw [abs_mul,abs_mul,abs_of_pos hz,abs_of_nonneg (show 0 ≤ w/z by dsimp [w]; positivity)]
      exact add_le_add (mul_le_mul_of_nonneg_left hD hz.le)
        (mul_le_mul (div_le_div_of_nonneg_right hw hz.le) hd (abs_nonneg _) (by positivity))
    _ = _ := by ring

end
end PersymmetricExtremals.Finite.CosineModel
