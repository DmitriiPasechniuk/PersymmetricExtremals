import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import PersymmetricExtremals.Chains.SineContinuum.CuspComplexTheta

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter Set Topology
open UpperHalfPlane hiding I
open scoped Real

noncomputable section

private theorem expTheta_norm (z : ℍ) (a : ℝ) :
    ‖Complex.exp (π*I*(a:ℂ)*(z:ℂ))‖ = Real.exp (-π*a*z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private theorem expTheta_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : ℍ => Complex.exp (π*I*(a:ℂ)*(z:ℂ))) atImInfty (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have him : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have h_neg : -π*a < 0 := by nlinarith only [mul_pos Real.pi_pos ha]
  simp_rw [expTheta_norm]
  exact Real.tendsto_exp_atBot.comp (him.const_mul_atTop_of_neg h_neg)

private theorem cuspComplexTheta_series_tendsto (a : ℤ → ℝ) (c : ℤ → ℂ)
    (ha : ∀ n, 0 ≤ a n) (hc : ∀ n, ‖c n‖ ≤ 1)
    (hdom : Summable (fun n => Real.exp (-π*a n))) :
    Tendsto (fun z : ℍ => ∑' n : ℤ, c n * Complex.exp (π*I*(a n:ℂ)*(z:ℂ))) atImInfty
      (𝓝 (∑' n : ℤ, if a n=0 then c n else 0)) := by
  apply tendsto_tsum_of_dominated_convergence hdom
  · intro n
    rcases (ha n).eq_or_lt with hn | hn
    · simp only [← hn, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, ite_true]
      exact tendsto_const_nhds
    · simp only [hn.ne', ite_false]
      simpa only [mul_zero] using (expTheta_tendsto_zero hn).const_mul (c n)
  · have hY : {z : ℍ | 1 ≤ z.im} ∈ atImInfty :=
      (atImInfty_mem _).mpr ⟨1, fun _ => id⟩
    filter_upwards [hY] with z hz n
    rw [norm_mul, expTheta_norm]
    calc
      _ ≤ 1 * Real.exp (-π*a n*z.im) := mul_le_mul_of_nonneg_right (hc n) (by positivity)
      _ ≤ _ := by
        rw [one_mul]
        apply Real.exp_le_exp.mpr
        have hpos : 0 ≤ π*a n := mul_nonneg Real.pi_pos.le (ha n)
        nlinarith only [mul_nonneg hpos (sub_nonneg.mpr hz)]

theorem cuspComplexTheta_limit_two :
    Tendsto (fun z : ℍ => cuspComplexThetaTwo z) atImInfty (𝓝 0) := by
  let a (n : ℤ) : ℝ := ((n:ℝ)+1/2)^2
  have ha : ∀ n, 0 ≤ a n := fun n => sq_nonneg _
  have hz (n : ℤ) : a n ≠ 0 := by
    have hn : (n:ℝ)+1/2 ≠ 0 := by
      intro h
      have h₂ : 2*(n:ℝ) = -1 := by linarith
      have h₃ : (2:ℤ)*n = -1 := by exact_mod_cast h₂
      omega
    exact pow_ne_zero _ hn
  have h := cuspComplexTheta_series_tendsto a (fun _ => 1) ha (by simp) (by
    convert gaussianTheta_summable (1/2) zero_lt_one using 1
    ext n
    simp [a, gaussianThetaTerm])
  have hv : (∑' n : ℤ, if a n = 0 then (1:ℂ) else 0) = 0 := by simp [hz]
  rw [hv] at h
  refine h.congr fun z => ?_
  rw [cuspComplexThetaTwo_series]
  simp only [a, ofReal_pow, ofReal_add, ofReal_intCast, ofReal_div, ofReal_one, ofReal_ofNat, one_mul]

private theorem cuspTheta_limit_integer {c : ℤ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (h0 : c 0 = 1) :
    Tendsto (fun z : ℍ => ∑' n : ℤ, c n * Complex.exp (π*I*(n:ℂ)^2*(z:ℂ))) atImInfty (𝓝 1) := by
  let a (n : ℤ) : ℝ := (n:ℝ)^2
  have h := cuspComplexTheta_series_tendsto a c (fun n => sq_nonneg _) hc (by
    convert gaussianTheta_summable 0 zero_lt_one using 1
    ext n
    simp [a, gaussianThetaTerm])
  have hv : (∑' n : ℤ, if a n = 0 then c n else 0) = 1 := by
    rw [tsum_eq_single (0:ℤ)]
    · simp [a,h0]
    · intro n hn
      simp [a, hn]
  rw [hv] at h
  simpa only [a, ofReal_pow, ofReal_intCast] using h

theorem cuspComplexTheta_limit_three :
    Tendsto (fun z : ℍ => cuspComplexThetaThree z) atImInfty (𝓝 1) := by
  simpa only [cuspComplexThetaThree_series, one_mul] using
    (cuspTheta_limit_integer (c := fun _ => 1) (by simp) rfl)

theorem cuspComplexTheta_limit_four :
    Tendsto (fun z : ℍ => cuspComplexThetaFour z) atImInfty (𝓝 1) := by
  simpa only [cuspComplexThetaFour_series] using
    (cuspTheta_limit_integer (c := fun n => (-1:ℂ)^n) (by simp [norm_zpow]) (by simp))

theorem cuspComplexTheta_normalized_two_limit :
    Tendsto (fun z : ℍ => jacobiTheta₂ ((z:ℂ)/2) z) atImInfty (𝓝 2) := by
  let a (n : ℤ) : ℝ := (n:ℝ)*(n+1)
  have ha (n : ℤ) : 0 ≤ a n := by
    have hn : n ≤ -1 ∨ 0 ≤ n := by omega
    have h : 0 ≤ n*(n+1) := by
      rcases hn with hn | hn
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · positivity
    dsimp [a]
    exact_mod_cast h
  have hd : Summable (fun n => Real.exp (-π*a n)) := by
    refine ((gaussianTheta_summable (1/2) zero_lt_one).mul_left (Real.exp (π/4))).congr fun n => ?_
    rw [gaussianThetaTerm, mul_one, ← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have h := cuspComplexTheta_series_tendsto a (fun _ => 1) ha (by simp) hd
  have heq (n : ℤ) : a n = 0 ↔ n = 0 ∨ n = -1 := by
    simp only [a, mul_eq_zero, Int.cast_eq_zero]
    have h' : (n : ℝ) + 1 = 0 ↔ n = -1 := by
      constructor
      · intro h
        have hh : (n:ℝ) = -1 := by linarith
        exact_mod_cast hh
      · intro h; rw [h]; norm_num
    rw [h']
  let G₀ (n : ℤ) := if n=0 then (1:ℂ) else 0
  let G₁ (n : ℤ) := if n=-1 then (1:ℂ) else 0
  have h₀ : Summable G₀ := summable_of_ne_finset_zero (s := {0}) fun n hn => by
    simp only [Finset.mem_singleton] at hn
    simp only [G₀, hn, ite_false]
  have h₁ : Summable G₁ := summable_of_ne_finset_zero (s := {-1}) fun n hn => by
    simp only [Finset.mem_singleton] at hn
    simp only [G₁, hn, ite_false]
  have hf (n : ℤ) : (if a n = 0 then (1:ℂ) else 0) = G₀ n + G₁ n := by
    by_cases h₀ : n=0
    · simp [G₀,G₁,heq,h₀]
    · simp [G₀,G₁,heq,h₀]
  have h_one (j : ℤ) : (∑' n : ℤ, if n=j then (1:ℂ) else 0) = 1 := by
    rw [tsum_eq_single j]
    · simp
    · intro k hk; simp [hk]
  have hsum : (∑' n : ℤ, if a n=0 then (1:ℂ) else 0) = 2 := by
    simp_rw [hf]
    rw [h₀.tsum_add h₁, show (∑' n, G₀ n) = 1 from h_one 0,
      show (∑' n, G₁ n) = 1 from h_one (-1), one_add_one_eq_two]
  rw [hsum] at h
  refine h.congr fun z => ?_
  rw [jacobiTheta₂]
  apply tsum_congr
  intro n
  rw [one_mul, jacobiTheta₂_term]
  congr 1
  simp only [a, ofReal_mul, ofReal_add, ofReal_intCast, ofReal_one]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
