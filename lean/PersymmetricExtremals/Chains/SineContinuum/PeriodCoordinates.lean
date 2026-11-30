import PersymmetricExtremals.Chains.SineContinuum.LegendrePolynomialBasis
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Coordinates and recursive moments in Section 6.6. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Polynomial Real Set MeasureTheory
open scoped Interval

/-- The printed shifted Legendre coefficient. -/
def periodCoefficient (n i : ℕ) : ℝ :=
  (-1:ℝ)^i*(n.choose i : ℝ)*((n+i).choose i : ℝ)

theorem periodCoefficient_eq (n i : ℕ) : (shifted n).coeff i = periodCoefficient n i := by
  rw [shifted_coeff, periodCoefficient, Nat.choose_symm_add]

theorem periodCoefficient_expansion (n : ℕ) (v : ℝ) :
    legendre n (1-2*v) = ∑ i ∈ Finset.range (n+1), periodCoefficient n i*v^i := by
  have hd : (shifted n).natDegree < n+1 :=
    (legendreSequence.natDegree_eq n).trans_lt (Nat.lt_succ_self n)
  rw [legendre, show (1-(1-2*v))/2=v by ring]
  conv_lhs => rw [as_sum_range' _ _ hd]
  simp only [eval_finsetSum, eval_monomial, periodCoefficient_eq]

def periodL (z : ℝ) : ℝ := -log z

def periodX (z : ℝ) : ℝ := 1-z

def periodY (z : ℝ) : ℝ := 2*z-z^2

/-- The recursion for the moments of the Abel adjoint. -/
def periodJ : ℕ → ℝ → ℝ
  | 0, z => log 2+periodL z+log (1-z/2)
  | i+1, z => periodX z/((i:ℝ)+1)+(1-1/(2*((i:ℝ)+1)))*periodY z*periodJ i z

theorem periodJ_zero (z : ℝ) : periodJ 0 z = log 2+periodL z+log (1-z/2) := rfl

theorem periodJ_succ (i : ℕ) (z : ℝ) :
    periodJ (i+1) z = periodX z/((i:ℝ)+1)+(1-1/(2*((i:ℝ)+1)))*periodY z*periodJ i z := rfl

theorem periodX_nonneg {z : ℝ} (hz : z ∈ Ioc 0 1) : 0 ≤ periodX z := sub_nonneg.mpr hz.2

theorem periodY_pos {z : ℝ} (hz : z ∈ Ioc 0 1) : 0 < periodY z := by
  have h : 0 < z*(2-z) := mul_pos hz.1 (by linarith [hz.2])
  unfold periodY
  nlinarith

theorem periodY_add_X_sq (z : ℝ) : periodY z+periodX z^2 = 1 := by
  unfold periodY periodX
  ring

theorem periodJ_zero_log {z : ℝ} (hz : z ∈ Ioc 0 1) :
    periodJ 0 z = 2*log ((1+periodX z)/sqrt (periodY z)) := by
  have hp : 0 < 2-z := by linarith [hz.2]
  have hq : 0 < (1:ℝ)-z/2 := by linarith [hz.2]
  have hpp : 1+periodX z ≠ 0 := by unfold periodX; linarith [hz.2]
  rw [periodJ_zero, periodL, log_div hpp (sqrt_pos_of_pos (periodY_pos hz)).ne',
    log_sqrt (periodY_pos hz).le, show periodY z=z*(2-z) by unfold periodY; ring,
    log_mul hz.1.ne' hp.ne', show 1+periodX z=2-z by unfold periodX; ring,
    show 2-z=2*(1-z/2) by ring, log_mul two_ne_zero hq.ne']
  ring

/-- Removing the square-root singularity in the Abel adjoint moment. -/
theorem periodJ_chart {z : ℝ} (hz : z ∈ Ioc 0 1) (i : ℕ) :
    (∫ v in Ioo (periodY z) 1, v^((i:ℝ)-1/2) / sqrt (v-periodY z)) =
      2*∫ t in (0:ℝ)..periodX z, (periodY z+t^2)^((i:ℝ)-1/2) := by
  let y := periodY z
  let x := periodX z
  let g (t : ℝ) := y+t^2
  have hp := periodY_pos hz
  have hx := periodX_nonneg hz
  have hgx : y+x^2 = 1 := periodY_add_X_sq z
  by_cases hx' : x=0
  · have hy1 : y=1 := by simpa [hx'] using hgx
    change (∫ v in Ioo y 1, v^((i:ℝ)-1/2) / sqrt (v-y)) =
      2*∫ t in (0:ℝ)..x, g t^((i:ℝ)-1/2)
    rw [hy1,hx',Ioo_self, setIntegral_empty, intervalIntegral.integral_same, mul_zero]
  let f (v : ℝ) := v^((i:ℝ)-1/2) / sqrt (v-y)
  have hg : Continuous g := by unfold g; fun_prop
  have hm : StrictMonoOn g (Icc 0 x) := by
    intro t ht s _ hts
    exact add_lt_add_right (pow_lt_pow_left₀ hts ht.1 (by decide : (2:ℕ)≠0)) y
  have himage : g '' Ioo 0 x = Ioo y 1 := by
    rw [hg.continuousOn.image_Ioo_of_strictMonoOn hx hm]
    have h0 : g 0 = y := by simp [g]
    have h1 : g x = 1 := hgx
    rw [h0,h1]
  have hd (t : ℝ) (_ : t ∈ Ioo 0 x) : HasDerivWithinAt g (2*t) (Ioo 0 x) t := by
    have h := ((hasDerivAt_id t).pow 2).const_add y
    have hh : HasDerivAt g _ t := h
    apply (hh.congr_deriv ?_).hasDerivWithinAt
    norm_num [id]
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hd
    ((hm.mono Ioo_subset_Icc_self).monotoneOn) f
  have he : EqOn (fun t => (2*t) • f (g t)) (fun t => 2*(g t)^((i:ℝ)-1/2)) (Ioo 0 x) := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    simp only [f, smul_eq_mul, g, add_sub_cancel_left, sqrt_sq ht.1.le]
    field_simp [ht0]
  rw [himage, setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul] at h
  change (∫ v in Ioo y 1, f v) = 2*∫ t in (0:ℝ)..x, (g t)^((i:ℝ)-1/2)
  rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo]
  exact h


private theorem periodJ_chart_zero {z : ℝ} (hz : z ∈ Ioc 0 1) :
    periodJ 0 z = 2*∫ t in (0:ℝ)..periodX z, (periodY z+t^2)^(-(1/2:ℝ)) := by
  let y := periodY z
  let x := periodX z
  let g (t : ℝ) := y+t^2
  have hy : 0 < y := periodY_pos hz
  have hx : 0 ≤ x := periodX_nonneg hz
  have hg (t : ℝ) : 0 < g t := hy.trans_le (le_add_of_nonneg_right (sq_nonneg t))
  have gd (t : ℝ) : HasDerivAt g (2*t) t := by
    simpa [g,id] using ((hasDerivAt_id t).pow 2).const_add y
  let H (t : ℝ) := log (t+sqrt (g t))
  have hDer (t : ℝ) (ht : t ∈ [[(0:ℝ), x]]) : HasDerivAt H ((g t)^(-(1/2:ℝ))) t := by
    rw [uIcc_of_le hx] at ht
    have hs : 0 < sqrt (g t) := sqrt_pos_of_pos (hg t)
    have htS : 0 < t+sqrt (g t) := add_pos_of_nonneg_of_pos ht.1 hs
    have h := ((hasDerivAt_id t).add ((gd t).sqrt (hg t).ne')).log htS.ne'
    have hh : HasDerivAt H _ t := h
    apply hh.congr_deriv
    rw [rpow_neg (hg t).le, ← sqrt_eq_rpow]
    simp only [Pi.add_apply, id_eq]
    field_simp [hs.ne', htS.ne']
    ring
  have hC : Continuous (fun t => (g t)^(-(1/2:ℝ))) :=
    (by unfold g; fun_prop : Continuous g).rpow_const (fun t => Or.inl (hg t).ne')
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hDer (hC.intervalIntegrable 0 x)
  rw [periodJ_zero_log hz]
  change 2*log ((1+x)/sqrt y) = 2*∫ t in (0:ℝ)..x, (g t)^(-(1/2:ℝ))
  rw [hInt]
  have hx1 : g x = 1 := periodY_add_X_sq z
  have h0 : g 0 = y := by simp [g]
  rw [log_div (by linarith [hx] : 1+x ≠ 0) (sqrt_pos_of_pos hy).ne']
  simp [H, hx1, h0, add_comm]

private theorem periodJ_chart_integral {z : ℝ} (hz : z ∈ Ioc 0 1) (i : ℕ) :
    periodJ i z = 2*∫ t in (0:ℝ)..periodX z, (periodY z+t^2)^((i:ℝ)-1/2) := by
  let y := periodY z
  let x := periodX z
  let g (t : ℝ) := y+t^2
  have hy : 0 < y := periodY_pos hz
  have hg (t : ℝ) : 0 < g t := hy.trans_le (le_add_of_nonneg_right (sq_nonneg t))
  have gd (t : ℝ) : HasDerivAt g (2*t) t := by
    simpa [g,id] using ((hasDerivAt_id t).pow 2).const_add y
  have hC (r : ℝ) : Continuous (fun t => (g t)^r) :=
    (by unfold g; fun_prop : Continuous g).rpow_const (fun t => Or.inl (hg t).ne')
  induction i with
  | zero =>
    simpa only [Nat.cast_zero, zero_sub] using periodJ_chart_zero hz
  | succ i ih =>
    set r : ℝ := (i:ℝ)+1/2 with hr
    let H (t : ℝ) := t*(g t)^r
    have hDer (t : ℝ) : HasDerivAt H
        ((2*((i:ℝ)+1))*(g t)^r - (2*(i:ℝ)+1)*y*(g t)^(r-1)) t := by
      have h := (hasDerivAt_id t).mul ((gd t).rpow_const (p := r) (Or.inl (hg t).ne'))
      have hh : HasDerivAt H _ t := h
      apply hh.congr_deriv
      dsimp only [id]
      rw [rpow_sub_one (hg t).ne']
      dsimp [r,g]
      field_simp [(hg t).ne']
      ring
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDer t)
      ((((hC r).const_mul (2*((i:ℝ)+1))).sub
        ((hC (r-1)).const_mul ((2*(i:ℝ)+1)*y))).intervalIntegrable (μ := volume) 0 x)
    rw [intervalIntegral.integral_sub
        (((hC r).const_mul (2*((i:ℝ)+1))).intervalIntegrable _ _)
        (((hC (r-1)).const_mul ((2*(i:ℝ)+1)*y)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
    have hEnd : H x - H 0 = x := by
      have hxOne : g x = 1 := by exact periodY_add_X_sq z
      simp [H, hxOne]
    rw [hEnd] at hI
    rw [periodJ_succ, ih]
    change x/((i:ℝ)+1)+(1-1/(2*((i:ℝ)+1)))*y*(2*∫ t in (0:ℝ)..x, (g t)^((i:ℝ)-1/2)) =
      2*∫ t in (0:ℝ)..x, (g t)^((↑i.succ:ℝ)-1/2)
    rw [show (↑i.succ:ℝ)-1/2 = r by rw [Nat.cast_succ, hr]; ring,
      show (i:ℝ)-1/2 = r-1 by rw [hr]; ring]
    have hi : (i:ℝ)+1 ≠ 0 := by positivity
    field_simp [hi]
    linear_combination -hI

theorem periodJ_integral {z : ℝ} (hz : z ∈ Ioc 0 1) (i : ℕ) :
    periodJ i z = ∫ v in Ioo (periodY z) 1, v^((i:ℝ)-1/2)/sqrt (v-periodY z) :=
  (periodJ_chart_integral hz i).trans (periodJ_chart hz i).symm

theorem periodJ_bounds {z : ℝ} (hz : z ∈ Ioc 0 1) (i : ℕ) :
    0 ≤ periodJ i z ∧ periodJ i z ≤ periodJ 0 z ∧ periodJ 0 z ≤ log 2+periodL z := by
  let y := periodY z
  let x := periodX z
  let g (t : ℝ) := y+t^2
  have hy : 0 < y := periodY_pos hz
  have hx : 0 ≤ x := periodX_nonneg hz
  have hg (t : ℝ) : 0 < g t := hy.trans_le (le_add_of_nonneg_right (sq_nonneg t))
  have hC (r : ℝ) : Continuous (fun t => (g t)^r) :=
    (by unfold g; fun_prop : Continuous g).rpow_const (fun t => Or.inl (hg t).ne')
  have hMono :
      (∫ t in (0:ℝ)..x, (g t)^((i:ℝ)-1/2)) ≤ ∫ t in (0:ℝ)..x, (g t)^((0:ℝ)-1/2) := by
    apply intervalIntegral.integral_mono_on hx ((hC _).intervalIntegrable 0 x) ((hC _).intervalIntegrable 0 x)
    intro t ht
    have hLe : g t ≤ 1 := by
      have hY : y+x^2 = 1 := periodY_add_X_sq z
      unfold g
      rw [← hY]
      exact add_le_add_right (pow_le_pow_left₀ ht.1 ht.2 2) _
    exact rpow_le_rpow_of_exponent_ge (hg t) hLe (sub_le_sub_right (Nat.cast_nonneg i) _)
  refine ⟨?_,?_,?_⟩
  · rw [periodJ_chart_integral hz i]
    exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hx fun t _ =>
      rpow_nonneg (hg t).le _)
  · rw [periodJ_chart_integral hz i, periodJ_chart_integral hz 0, Nat.cast_zero]
    exact mul_le_mul_of_nonneg_left hMono (by norm_num)
  · rw [periodJ_zero]
    apply add_le_of_nonpos_right
    exact log_nonpos (by linarith [hz.2]) (by linarith [hz.1])

end

end PersymmetricExtremals.Chains.SineContinuum
