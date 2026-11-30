import PersymmetricExtremals.Finite.CosineLegendreEdgeGap
import PersymmetricExtremals.Finite.CosineLegendreEdgeMidpoint

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem legendreEdgeFlow_scaled_charge (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1), ∀ m : Fin n,
      let h := legendreStep β n
      let v := legendreShift β
      let a := legendreNode β n m.castSucc
      let b := legendreNode β n m.succ
      let x := legendreEdge β n m
      let z := sin x
      let r := legendreEdgeRatio β n m
      let f := legendreEdgeBranch β n i m
      let c := edgeConductance (betaModel hβ n) (betaGround hβ n) m
      legendreScale β n*(legendreEdgeFlow β n i m)^2/c =
        h*z*(deriv f x)^2/(1-r) ∧
      legendreScale β n*(legendreEdgeFlow β n i m)^2/c ≤
        (∫ s in a..b, sin s*(deriv f s)^2) + h^3*legendreEdgeWeightSecondMax β n i m/24 +
          C*(v-1/2)^2*h^3*(legendreEdgeMaximum β n i m 1)^2/z := by
  obtain ⟨δ,hδ,hδ'⟩ := legendreEdge_ratio_bounds hβ
  refine ⟨1/δ,one_div_pos.mpr hδ,?_⟩
  intro n i m
  dsimp only
  let h := legendreStep β n
  let v := legendreShift β
  let a := legendreNode β n m.castSucc
  let b := legendreNode β n m.succ
  let x := legendreEdge β n m
  let z := sin x
  let t := legendreNode β n i
  let s₀ := sin (v*h)
  let f := legendreEdgeBranch β n i m
  let d := deriv f x
  let r := legendreEdgeRatio β n m
  let c := edgeConductance (betaModel hβ n) (betaGround hβ n) m
  let T := h*(z*d^2)
  let M := legendreEdgeMaximum β n i m 1
  let Q := (v-1/2)^2*h^3*M^2/z
  have hh := legendreStep_pos hβ n
  have hx := legendreEdge_between hβ m
  have hx' := legendreEdgeCell_subset_angular hβ m (show x ∈ legendreEdgeCell β n m from
    ⟨hx.1.le,hx.2.le⟩)
  have hz : 0 < z := sin_pos_of_pos_of_lt_pi hx'.1 hx'.2
  have hs : 0 < s₀ := by
    have hn := legendreNode_mem hβ (0 : Fin (n+1))
    rw [show legendreNode β n (0 : Fin (n+1)) = v*h by simp [legendreNode,v,h]] at hn
    exact sin_pos_of_pos_of_lt_pi hn.1 hn.2
  obtain ⟨h₀,hr₁,hr₂,hr₃⟩ := hδ' n m
  have hr : δ ≤ 1-r := by
    have H := hr₁.trans hr₂
    change r ≤ 1-δ at H
    linarith only [H]
  have hr' : 0 < 1-r := hδ.trans_le hr
  have hratio : r=sin ((v-1/2)*h)^2/z^2 := rfl
  have hc := half_conductance_sine_difference (betaRight_pos hβ) m
  change c=(z^2-sin ((v-1/2)*h)^2)/(2*s₀*z) at hc
  have hc' : c=z*(1-r)/(2*s₀) := by
    have hprod : z^2*r = sin ((v-1/2)*h)^2 := by
      rw [hratio]
      field_simp [hz.ne']
    have hnum : z^2-sin ((v-1/2)*h)^2=z^2*(1-r) := by
      rw [← hprod]
      ring
    rw [hc,hnum]
    field_simp [hs.ne',hz.ne']
  have hk : legendreEdgeFlow β n i m = -z*d := by
    have hne := (legendreBoundary_ne_node hβ m.castSucc i).2
    rw [Fin.val_castSucc,legendreBoundary_inner] at hne
    unfold legendreEdgeFlow
    rw [kernelFlux_eq_neg_sin_deriv (legendreNode_mem hβ i) ⟨hx'.1.le,hx'.2.le⟩ hne,
      ← legendreEdgeBranch_deriv_eq_kernel hβ i m]
  have hform : legendreScale β n*(legendreEdgeFlow β n i m)^2/c = T/(1-r) := by
    rw [hk,hc']
    change (h/(2*s₀))*(-z*d)^2/(z*(1-r)/(2*s₀)) = _
    field_simp [hs.ne',hz.ne',hr'.ne']
    ring
  constructor
  · change legendreScale β n*(legendreEdgeFlow β n i m)^2/c=h*z*d^2/(1-r)
    rw [hform]
    dsimp only [T]
    ring
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hM : |d| ≤ M := by
    change |deriv f x| ≤ M
    rw [← iteratedDeriv_one]
    exact (legendreEdgeMaximum_spec hβ i m (by norm_num) (by norm_num)).2 x ⟨hx.1.le,hx.2.le⟩
  have hsquare : d^2 ≤ M^2 := by
    rw [← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg _) hM 2
  have hrt : r*T ≤ Q := by
    calc
      _ ≤ ((v-1/2)^2*h^2/z^2)*T := mul_le_mul_of_nonneg_right hr₃ hT
      _ = ((v-1/2)^2*h^3/z)*d^2 := by dsimp only [T]; field_simp [hz.ne']
      _ ≤ ((v-1/2)^2*h^3/z)*M^2 := mul_le_mul_of_nonneg_left hsquare (by positivity)
      _ = _ := by dsimp only [Q]; ring
  have hcmp : r*T/(1-r) ≤ (1/δ)*Q := by
    calc
      _ ≤ Q/(1-r) := div_le_div_of_nonneg_right hrt hr'.le
      _ ≤ Q/δ := div_le_div_of_nonneg_left (by dsimp [Q]; positivity) hδ hr
      _ = _ := by ring
  have hquad := (abs_le.mp (legendreEdge_energy_midpoint_bound hβ i m)).1
  have hmid : T ≤ (∫ s in a..b, sin s*(deriv f s)^2)+h^3*legendreEdgeWeightSecondMax β n i m/24 := by
    change -(h^3*legendreEdgeWeightSecondMax β n i m/24) ≤
      (∫ s in a..b,sin s*(deriv f s)^2)-T at hquad
    linarith only [hquad]
  change legendreScale β n*(legendreEdgeFlow β n i m)^2/c ≤
    (∫ s in a..b, sin s*(deriv f s)^2)+h^3*legendreEdgeWeightSecondMax β n i m/24+
      (1/δ)*(v-1/2)^2*h^3*M^2/z
  rw [hform,show T/(1-r) = T + r*T/(1-r) by field_simp [hr'.ne']; ring]
  have h := add_le_add hmid hcmp
  simpa only [Q,mul_div_assoc,mul_assoc] using h

end
end PersymmetricExtremals.Finite.CosineModel
