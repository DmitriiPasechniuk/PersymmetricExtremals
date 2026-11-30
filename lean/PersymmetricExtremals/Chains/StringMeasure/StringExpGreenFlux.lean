import PersymmetricExtremals.Chains.StringMeasure.StringExpSolutions

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory Filter Set
open scoped Topology

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

def stringExpGreenLeftSlope (z y : ℝ) : ℝ :=
  (stringExpSolution m hm hc (-1) z/2)*deriv (stringExpSolution m hm hc 1) y

def stringExpGreenRightSlope (z y : ℝ) : ℝ :=
  (stringExpSolution m hm hc 1 z/2)*deriv (stringExpSolution m hm hc (-1)) y

def stringExpGreenSlope (z y : ℝ) : ℝ :=
  if y ≤ z then stringExpGreenLeftSlope m hm hc z y else stringExpGreenRightSlope m hm hc z y

theorem stringExpGreenSlope_jump (z : ℝ) :
    stringExpGreenRightSlope m hm hc z z-stringExpGreenLeftSlope m hm hc z z = -1 := by
  unfold stringExpGreenRightSlope stringExpGreenLeftSlope
  linear_combination (1/2:ℝ)*stringExpSolution_wronskian m hm hc z

theorem stringExpGreen_derivative (z : ℝ) {y : ℝ} (hy : y ≠ z) :
    HasDerivAt (fun w => stringExpGreen m hm hc w z) (stringExpGreenSlope m hm hc z y) y := by
  have hl := (stringExpSolution_ode m hm hc 1 (by norm_num)).1 y
  have hr := (stringExpSolution_ode m hm hc (-1) (by norm_num)).1 y
  rcases lt_or_gt_of_ne hy with hy | hy
  · rw [stringExpGreenSlope,ite_eq_left hy.le]
    have h : HasDerivAt (fun q => (stringExpSolution m hm hc (-1) z/2)*stringExpSolution m hm hc 1 q)
        (stringExpGreenLeftSlope m hm hc z y) y := by
      rw [stringExpGreenLeftSlope,hl.deriv]
      exact hl.const_mul _
    apply h.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hy] with q hq
    unfold stringExpGreen
    rw [min_eq_left hq.le,max_eq_right hq.le]
    ring
  · rw [stringExpGreenSlope,ite_eq_right hy.not_ge]
    have h : HasDerivAt (fun q => (stringExpSolution m hm hc 1 z/2)*stringExpSolution m hm hc (-1) q)
        (stringExpGreenRightSlope m hm hc z y) y := by
      rw [stringExpGreenRightSlope,hr.deriv]
      exact hr.const_mul _
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with q hq
    unfold stringExpGreen
    rw [min_eq_right hq.le,max_eq_left hq.le]
    ring

theorem stringExpGreen_continuous (z : ℝ) : Continuous (fun y => stringExpGreen m hm hc y z) := by
  have h₁ : Continuous (stringExpSolution m hm hc 1) :=
    continuous_iff_continuousAt.2 fun y =>
      ((stringExpSolution_ode m hm hc 1 (by norm_num)).1 y).continuousAt
  have h₂ : Continuous (stringExpSolution m hm hc (-1)) :=
    continuous_iff_continuousAt.2 fun y =>
      ((stringExpSolution_ode m hm hc (-1) (by norm_num)).1 y).continuousAt
  unfold stringExpGreen
  exact ((h₁.comp (continuous_id.min continuous_const)).mul
    (h₂.comp (continuous_id.max continuous_const))).div_const 2

theorem stringExpGreen_free_ends (z : ℝ) :
    ∃ A B : ℝ, A<z ∧ z<B ∧
      (∀ y ≤ A, stringDensity m hm hc y = 0 ∧ stringExpGreenSlope m hm hc z y = 0) ∧
      (∀ y ≥ B, stringDensity m hm hc y = 0 ∧ stringExpGreenSlope m hm hc z y = 0) := by
  let e := coordinateIso m hm hc
  obtain ⟨a,b,_,ha,hb⟩ := compact_support_bounds m hc
  let A := min (e a) z - 1
  let B := max (e b) z + 1
  have hAz : A < z := (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
  have hzB : z < B := (le_max_right _ _).trans_lt (lt_add_one _)
  have haA : A < e a := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  have hbB : e b < B := (le_max_left _ _).trans_lt (lt_add_one _)
  have hleft (y : ℝ) (hy : y < e a) :
      stringExpSolution m hm hc 1 y = Real.sqrt (proportionality m hm) := by
    have hx : e.symm y < a := (e.symm.strictMono hy).trans_eq (e.symm_apply_apply a)
    have h := stringExpSolution_left m hm hc (x := e.symm y) (fun t ht => ha t (ht.trans hx))
    change stringExpSolution m hm hc 1 (e (e.symm y)) = _ at h
    rwa [e.apply_symm_apply] at h
  have hright (y : ℝ) (hy : e b < y) :
      stringExpSolution m hm hc (-1) y = (Real.sqrt (proportionality m hm))⁻¹ := by
    have hx : b < e.symm y := (e.symm_apply_apply b).symm.trans_lt (e.symm.strictMono hy)
    have h := stringExpSolution_right m hm hc (x := e.symm y) (fun t ht => hb t (hx.trans ht))
    change stringExpSolution m hm hc (-1) (e (e.symm y)) = _ at h
    rwa [e.apply_symm_apply] at h
  refine ⟨A,B,hAz,hzB,?_,?_⟩
  · intro y hy
    have hy' := hy.trans_lt haA
    have hx : e.symm y < a := (e.symm.strictMono hy').trans_eq (e.symm_apply_apply a)
    constructor
    · unfold stringDensity
      change m.value (e.symm y)*_/_ = 0
      rw [ha _ hx,zero_mul,zero_div]
    · have he : stringExpSolution m hm hc 1 =ᶠ[𝓝 y] fun _ => Real.sqrt (proportionality m hm) := by
        filter_upwards [Iio_mem_nhds hy'] with t ht using hleft t ht
      have hd := ((hasDerivAt_const y (Real.sqrt (proportionality m hm))).congr_of_eventuallyEq he).deriv
      rw [stringExpGreenSlope,ite_eq_left (hy.trans hAz.le),stringExpGreenLeftSlope,hd,mul_zero]
  · intro y hy
    have hy' := hbB.trans_le hy
    have hx : b < e.symm y := (e.symm_apply_apply b).symm.trans_lt (e.symm.strictMono hy')
    constructor
    · unfold stringDensity
      change m.value (e.symm y)*_/_ = 0
      rw [hb _ hx,zero_mul,zero_div]
    · have he : stringExpSolution m hm hc (-1) =ᶠ[𝓝 y] fun _ => (Real.sqrt (proportionality m hm))⁻¹ := by
        filter_upwards [Ioi_mem_nhds hy'] with t ht using hright t ht
      have hd := ((hasDerivAt_const y ((Real.sqrt (proportionality m hm))⁻¹)).congr_of_eventuallyEq he).deriv
      rw [stringExpGreenSlope,ite_eq_right (hzB.trans_le hy).not_ge,stringExpGreenRightSlope,hd,mul_zero]

end
end PersymmetricExtremals.Chains.StringMeasure
