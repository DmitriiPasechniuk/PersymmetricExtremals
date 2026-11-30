import PersymmetricExtremals.Chains.SineContinuum.LegendreRecurrence
import PersymmetricExtremals.Chains.SineContinuum.LegendreSymmetry
import PersymmetricExtremals.Chains.SineContinuum.RealLegendreQ

/-! The adjacent derivative identity for the Neumann integral. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Polynomial Set
open scoped Interval

private theorem shifted_adjacent_derivative (n : ℕ) :
    X*((shifted n).derivative+(shifted (n+1)).derivative) =
      C ((n:ℝ)+1)*(shifted (n+1)-shifted n) := by
  have he : (1-X : Polynomial ℝ) ≠ 0 := by
    intro hz
    have h := congrArg (fun p : Polynomial ℝ => p.eval (0:ℝ)) hz
    simp at h
  have hne : C (2:ℝ)*(1-X) ≠ 0 := mul_ne_zero (C_ne_zero.mpr two_ne_zero) he
  apply mul_left_cancel₀ hne
  have hR := raising_shifted n
  have hL := lowering_shifted n
  simp only [raising,lowering,map_ofNat] at hR hL
  simp only [map_ofNat]
  linear_combination hR-hL

private theorem legendre_adjacent_derivative (n : ℕ) (t : ℝ) :
    (t-1)*(legendre₁ n t+legendre₁ (n+1) t) =
      ((n:ℝ)+1)*(legendre (n+1) t-legendre n t) := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval ((1-t)/2)) (shifted_adjacent_derivative n)
  simp only [eval_mul,eval_add,eval_X,eval_C,eval_sub] at h
  unfold legendre legendre₁
  linear_combination h

private theorem legendre_adjacent_left_endpoint (n : ℕ) :
    legendre n (-1)+legendre (n+1) (-1) = 0 := by
  have hOne (k : ℕ) : legendre k 1 = 1 := by
    simp [legendre,← coeff_zero_eq_eval_zero,shifted_coeff]
  rw [legendre_neg,legendre_neg,hOne,hOne,pow_succ]
  ring

theorem realLegendreQ_adjacent_derivative (n : ℕ) {x : ℝ} (hx : 1 < x) :
    (x-1)*(deriv (realLegendreQ n) x+deriv (realLegendreQ (n+1)) x) =
      ((n:ℝ)+1)*(realLegendreQ (n+1) x-realLegendreQ n x) := by
  let a (t : ℝ) := legendre n t+legendre (n+1) t
  let f (t : ℝ) := (t-1)*a t/(x-t)
  let p (t : ℝ) := ((n:ℝ)+1)*(legendre (n+1) t-legendre n t)/(x-t)
  let r (t : ℝ) := (x-1)*a t/(x-t)^2
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  have hcc : [[(-1:ℝ),1]] = Icc (-1:ℝ) 1 := uIcc_of_le hab
  have hDen (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : x-t ≠ 0 :=
    (sub_pos.mpr (ht.2.trans_lt hx)).ne'
  have hC (k : ℕ) : Continuous (legendre k) :=
    continuous_iff_continuousAt.mpr fun t => (legendre_derivative k t).continuousAt
  have hI (k m : ℕ) : IntervalIntegrable (fun t => legendre k t/(x-t)^m) volume (-1:ℝ) 1 :=
    ((hC k).continuousOn.div (by fun_prop) (fun t ht => pow_ne_zero m (hDen t ht))).intervalIntegrable_of_Icc hab
  have hP : IntervalIntegrable p volume (-1:ℝ) 1 := by
    simpa only [p,mul_div_assoc,sub_div,pow_one] using (((hI (n+1) 1).sub (hI n 1)).const_mul ((n:ℝ)+1))
  have hR : IntervalIntegrable r volume (-1:ℝ) 1 := by
    simpa only [r,a,mul_div_assoc,add_div] using (((hI n 2).add (hI (n+1) 2)).const_mul (x-1))
  have hF (t : ℝ) (ht : t ∈ [[(-1:ℝ),1]]) : HasDerivAt f (p t+r t) t := by
    have hd := hDen t (hcc ▸ ht)
    have hA : HasDerivAt a (legendre₁ n t+legendre₁ (n+1) t) t :=
      (legendre_derivative n t).add (legendre_derivative (n+1) t)
    have hF : HasDerivAt f _ t :=
      (((hasDerivAt_id t).sub_const 1).mul hA).div ((hasDerivAt_const t x).sub (hasDerivAt_id t)) hd
    convert hF using 1
    change p t+r t =
      ((1*a t+(t-1)*(legendre₁ n t+legendre₁ (n+1) t))*(x-t)-(t-1)*a t*(0-1))/(x-t)^2
    rw [legendre_adjacent_derivative n t]
    dsimp [p,r]
    field_simp [hd]
    ring
  have hLeft : f (-1) = 0 := by
    simp [f,a,legendre_adjacent_left_endpoint]
  have hRight : f 1 = 0 := by simp [f]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hP.add hR)
  rw [hLeft,hRight,sub_self,intervalIntegral.integral_add hP hR] at h
  have hP' : (∫ t in (-1:ℝ)..1, p t) =
      2*((n:ℝ)+1)*(realLegendreQ (n+1) x-realLegendreQ n x) := by
    simp_rw [p,mul_div_assoc,sub_div]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub]
    · simp only [realLegendreQ_formula]
      ring
    · simpa only [pow_one] using hI (n+1) 1
    · simpa only [pow_one] using hI n 1
  have hDeriv (k : ℕ) : deriv (realLegendreQ k) x =
      -(1/2:ℝ)*(∫ t in (-1:ℝ)..1, legendre k t/(x-t)^2) :=
    (realLegendreQ_hasDerivAt k hx).deriv
  have hR' : (∫ t in (-1:ℝ)..1, r t) =
      -2*(x-1)*(deriv (realLegendreQ n) x+deriv (realLegendreQ (n+1)) x) := by
    simp_rw [r,a,mul_div_assoc,add_div]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hI n 2) (hI (n+1) 2),hDeriv,hDeriv]
    ring
  rw [hP',hR'] at h
  linear_combination -(1/2:ℝ)*h

end

end PersymmetricExtremals.Chains.SineContinuum
