import PersymmetricExtremals.Chains.SineContinuum.ComplexLegendreQBoundary
import Mathlib.Algebra.Polynomial.Roots

/-! The real Ferrers equation and Wronskian obtained from Neumann's logarithmic decomposition. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Polynomial Real Set Filter
open scoped Topology

def legendreDifferential (eig : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  (1-X^2)*p.derivative.derivative - C 2*X*p.derivative + C eig*p

def legendreEigenvalue (n : ℕ) : ℝ := (n:ℝ)*(n+1)

private theorem legendreDifferential_eval (eig : ℝ) (p : Polynomial ℝ) (x : ℝ) :
    (legendreDifferential eig p).eval x =
      (1-x^2)*p.derivative.derivative.eval x - 2*x*p.derivative.eval x + eig*p.eval x := by
  simp only [legendreDifferential, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one]

private theorem legendrePolynomial_first (n : ℕ) (x : ℝ) :
    (legendrePolynomial n).derivative.eval x = legendre₁ n x := by
  have h := (legendrePolynomial n).hasDerivAt x
  rw [show (legendrePolynomial n).eval = legendre n from funext (legendrePolynomial_eval n)] at h
  exact h.unique (legendre_derivative n x)

private theorem legendrePolynomial_second (n : ℕ) (x : ℝ) :
    (legendrePolynomial n).derivative.derivative.eval x = legendre₂ n x := by
  have h := (legendrePolynomial n).derivative.hasDerivAt x
  rw [show (legendrePolynomial n).derivative.eval = legendre₁ n from funext (legendrePolynomial_first n)] at h
  exact h.unique (legendre₁_derivative n x)

theorem legendreDifferential_firstKind (n : ℕ) :
    legendreDifferential (legendreEigenvalue n) (legendrePolynomial n) = 0 := by
  apply Polynomial.funext
  intro x
  rw [legendreDifferential_eval, legendrePolynomial_second, legendrePolynomial_first,
    legendrePolynomial_eval, eval_zero]
  exact legendre_ode n x

private def exteriorLegendreLog (x : ℝ) : ℝ := (1/2)*log ((x+1)/(x-1))

private def interiorLegendreLog (x : ℝ) : ℝ := (1/2)*log ((1+x)/(1-x))

private def legendreLogSlope (x : ℝ) : ℝ := 1/(1-x^2)

private theorem exteriorLog_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt exteriorLegendreLog (legendreLogSlope x) x := by
  have hm : x-1 ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hp : x+1 ≠ 0 := by linarith
  have h := (((hasDerivAt_id x).add_const 1).div ((hasDerivAt_id x).sub_const 1) hm).log
    (div_ne_zero hp hm)
  have h' : HasDerivAt exteriorLegendreLog _ x := h.const_mul (1/2:ℝ)
  apply h'.congr_deriv
  dsimp [legendreLogSlope, id]
  have hs : 1-x^2 ≠ 0 := by nlinarith [sq_nonneg (x-1)]
  field_simp [hm, hp, hs]
  ring

private theorem interiorLog_deriv {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt interiorLegendreLog (legendreLogSlope x) x := by
  have hm : (1:ℝ)-x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hp : (1:ℝ)+x ≠ 0 := by linarith [hx.1]
  have h := (((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) hm).log
    (div_ne_zero hp hm)
  have h' : HasDerivAt interiorLegendreLog _ x := h.const_mul (1/2:ℝ)
  apply h'.congr_deriv
  dsimp [legendreLogSlope, id]
  have hs : 1-x^2 ≠ 0 := by
    rw [show 1-x^2=(1-x)*(1+x) by ring]
    exact mul_ne_zero hm hp
  field_simp [hm,hp,hs]
  ring

private theorem slope_deriv {x : ℝ} (hx : 1-x^2 ≠ 0) :
    HasDerivAt legendreLogSlope (2*x/(1-x^2)^2) x := by
  have h := (hasDerivAt_const x (1:ℝ)).div (((hasDerivAt_id x).pow 2).const_sub 1) hx
  have h' : HasDerivAt legendreLogSlope _ x := h
  apply h'.congr_deriv
  dsimp [id]
  ring

private def legendreLogModel (n : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (legendrePolynomial n).eval x*h x - (legendreLogRemainder n).eval x

private def legendreLogFirst (n : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (legendrePolynomial n).derivative.eval x*h x +
    (legendrePolynomial n).eval x*legendreLogSlope x - (legendreLogRemainder n).derivative.eval x

private def legendreLogSecond (n : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (legendrePolynomial n).derivative.derivative.eval x*h x +
    2*(legendrePolynomial n).derivative.eval x*legendreLogSlope x +
    (legendrePolynomial n).eval x*(2*x/(1-x^2)^2) -
      (legendreLogRemainder n).derivative.derivative.eval x

private theorem logModel_deriv (n : ℕ) {h : ℝ → ℝ} {x : ℝ}
    (hd : HasDerivAt h (legendreLogSlope x) x) :
    HasDerivAt (legendreLogModel n h) (legendreLogFirst n h x) x :=
  (((legendrePolynomial n).hasDerivAt x).mul hd).sub ((legendreLogRemainder n).hasDerivAt x)

private theorem logModel_second (n : ℕ) {h : ℝ → ℝ} {x : ℝ}
    (hd : HasDerivAt h (legendreLogSlope x) x) (hx : 1-x^2 ≠ 0) :
    HasDerivAt (legendreLogFirst n h) (legendreLogSecond n h x) x := by
  have hjet := ((((legendrePolynomial n).derivative.hasDerivAt x).mul hd).add
    (((legendrePolynomial n).hasDerivAt x).mul (slope_deriv hx))).sub
      ((legendreLogRemainder n).derivative.hasDerivAt x)
  have hh : HasDerivAt (legendreLogFirst n h) _ x := hjet
  apply hh.congr_deriv
  unfold legendreLogSecond
  ring

private theorem logModel_equation (n : ℕ) (h : ℝ → ℝ) {x : ℝ} (hx : 1-x^2 ≠ 0) :
    (1-x^2)*legendreLogSecond n h x-2*x*legendreLogFirst n h x+
      legendreEigenvalue n*legendreLogModel n h x =
        2*(legendrePolynomial n).derivative.eval x -
          (legendreDifferential (legendreEigenvalue n) (legendreLogRemainder n)).eval x := by
  have he := congrArg (fun p : Polynomial ℝ => p.eval x) (legendreDifferential_firstKind n)
  rw [legendreDifferential_eval, eval_zero] at he
  unfold legendreLogFirst legendreLogSecond legendreLogModel legendreLogSlope
  rw [legendreDifferential_eval]
  field_simp [hx]
  linear_combination (1-x^2)*h x*he

private theorem realLegendreQ_logModel (n : ℕ) {x : ℝ} (hx : 1 < x) :
    realLegendreQ n x = legendreLogModel n exteriorLegendreLog x := by
  have hn : (x:ℂ) ∈ legendreCutDomain := by
    rintro ⟨y,hy,hyx⟩
    have : y=x := Complex.ofReal_injective hyx
    linarith [hy.2]
  have h := complexLegendreQ_logarithm n hn
  have hpos : 0 ≤ (x+1)/(x-1) := by positivity
  rw [complexLegendreQ_ofReal, complexLegendre_ofReal, legendreLogRemainder_ofReal,
    show ((x:ℂ)+1)/((x:ℂ)-1) = Complex.ofReal ((x+1)/(x-1)) by push_cast; rfl,
    ← Complex.ofReal_log hpos] at h
  unfold legendreLogModel exteriorLegendreLog
  rw [legendrePolynomial_eval]
  have e := congrArg Complex.re h
  norm_num [Complex.mul_re, Complex.div_re] at e
  linear_combination e

theorem remainderEquation (n : ℕ) :
    legendreDifferential (legendreEigenvalue n) (legendreLogRemainder n) =
      C 2*(legendrePolynomial n).derivative := by
  apply sub_eq_zero.mp
  apply eq_zero_of_infinite_isRoot
  refine (Set.Ioi_infinite (1:ℝ)).mono ?_
  intro x hx
  have hx' : 1 < x := hx
  have hn : 1-x^2 ≠ 0 := by nlinarith [sq_nonneg (x-1)]
  have E : ∀ᶠ y in 𝓝 x, realLegendreQ n y = legendreLogModel n exteriorLegendreLog y :=
    (show ∀ᶠ y in 𝓝 x, 1 < y from Ioi_mem_nhds hx').mono (fun _ hy => realLegendreQ_logModel n hy)
  have E' : ∀ᶠ y in 𝓝 x, deriv (realLegendreQ n) y = legendreLogFirst n exteriorLegendreLog y :=
    (show ∀ᶠ y in 𝓝 x, 1 < y from Ioi_mem_nhds hx').mono fun y hy =>
      ((logModel_deriv n (exteriorLog_deriv hy)).congr_of_eventuallyEq
        ((show ∀ᶠ t in 𝓝 y, 1 < t from Ioi_mem_nhds hy).mono
          (fun _ ht => realLegendreQ_logModel n ht))).deriv
  have q1 := ((logModel_deriv n (exteriorLog_deriv hx')).congr_of_eventuallyEq E).deriv
  have q2 := ((logModel_second n (exteriorLog_deriv hx') hn).congr_of_eventuallyEq E').deriv
  have hQ := realLegendreQ_ode n hx'
  rw [q1, q2, realLegendreQ_logModel n hx'] at hQ
  have hmodel := logModel_equation n exteriorLegendreLog hn
  change (_ : Polynomial ℝ).eval x = 0
  rw [eval_sub, eval_mul, eval_C]
  unfold legendreEigenvalue at hmodel ⊢
  linarith

private theorem ferrersLogModel (n : ℕ) : ferrersLegendreQ n = legendreLogModel n interiorLegendreLog := by
  funext x
  rw [ferrersLegendreQ, legendreLogModel, legendrePolynomial_eval, interiorLegendreLog]
  ring

theorem ferrersLegendreQ_hasDerivAt (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (ferrersLegendreQ n) (legendreLogFirst n interiorLegendreLog x) x := by
  rw [ferrersLogModel]
  exact logModel_deriv n (interiorLog_deriv hx)

theorem ferrersLegendreQ_deriv_hasDerivAt (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (deriv (ferrersLegendreQ n)) (legendreLogSecond n interiorLegendreLog x) x := by
  have hin : 1-x^2 ≠ 0 := by
    rw [show 1-x^2=(1-x)*(1+x) by ring]
    exact mul_ne_zero (by linarith [hx.2]) (by linarith [hx.1])
  have hN : ∀ᶠ y in 𝓝 x, y ∈ Ioo (-1:ℝ) 1 := Ioo_mem_nhds hx.1 hx.2
  have E := hN.mono (fun _ hy => (ferrersLegendreQ_hasDerivAt n hy).deriv)
  exact (logModel_second n (interiorLog_deriv hx) hin).congr_of_eventuallyEq E

theorem ferrersLegendreQ_equation (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    (1-x^2)*deriv (deriv (ferrersLegendreQ n)) x -
      2*x*deriv (ferrersLegendreQ n) x + (n:ℝ)*(n+1)*ferrersLegendreQ n x = 0 := by
  have hin : 1-x^2 ≠ 0 := by
    rw [show 1-x^2=(1-x)*(1+x) by ring]
    exact mul_ne_zero (by linarith [hx.2]) (by linarith [hx.1])
  have hN : ∀ᶠ y in 𝓝 x, y ∈ Ioo (-1:ℝ) 1 := Ioo_mem_nhds hx.1 hx.2
  have E := hN.mono (fun _ hy => (ferrersLegendreQ_hasDerivAt n hy).deriv)
  rw [(ferrersLegendreQ_hasDerivAt n hx).deriv,
    ((logModel_second n (interiorLog_deriv hx) hin).congr_of_eventuallyEq E).deriv,
    ferrersLogModel]
  have he := logModel_equation n interiorLegendreLog hin
  rw [remainderEquation, eval_mul, eval_C, sub_self] at he
  exact he

private def wronskianPolynomial (p w : Polynomial ℝ) : Polynomial ℝ :=
  p^2+(1-X^2)*(p.derivative*w-p*w.derivative)

private theorem wronskianPolynomial_deriv (n : ℕ) :
    (wronskianPolynomial (legendrePolynomial n) (legendreLogRemainder n)).derivative = 0 := by
  let p := legendrePolynomial n
  let w := legendreLogRemainder n
  have h : (wronskianPolynomial p w).derivative =
      C 2*p*p.derivative+w*legendreDifferential (legendreEigenvalue n) p -
        p*legendreDifferential (legendreEigenvalue n) w := by
    simp [wronskianPolynomial, legendreDifferential, derivative_mul, derivative_pow, C_ofNat]
    ring
  change (wronskianPolynomial p w).derivative = _
  rw [h, show legendreDifferential (legendreEigenvalue n) p = 0 from legendreDifferential_firstKind n,
    show legendreDifferential (legendreEigenvalue n) w = C 2*p.derivative from remainderEquation n]
  ring

private theorem wronskianPolynomial_value (n : ℕ) :
    wronskianPolynomial (legendrePolynomial n) (legendreLogRemainder n) = 1 := by
  let W := wronskianPolynomial (legendrePolynomial n) (legendreLogRemainder n)
  have h : W = C (W.coeff 0) := eq_C_of_derivative_eq_zero (wronskianPolynomial_deriv n)
  have he : W.eval 1 = 1 := by
    dsimp [W,wronskianPolynomial]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, one_pow, sub_self, zero_mul, add_zero]
    rw [legendrePolynomial_eval, legendre, sub_self, zero_div, ← coeff_zero_eq_eval_zero, shifted_coeff]
    simp
  have h0 : W.coeff 0 = 1 := by
    rw [h, eval_C] at he
    exact he
  change W = _
  rw [h,h0,C_1]

theorem ferrersLegendre_wronskian (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    legendre n x*deriv (ferrersLegendreQ n) x - deriv (legendre n) x*ferrersLegendreQ n x =
      1/(1-x^2) := by
  have hn : 1-x^2 ≠ 0 := by
    rw [show 1-x^2=(1-x)*(1+x) by ring]
    exact mul_ne_zero (by linarith [hx.2]) (by linarith [hx.1])
  have hW := congrArg (fun p : Polynomial ℝ => p.eval x) (wronskianPolynomial_value n)
  simp only [wronskianPolynomial, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one] at hW
  rw [(ferrersLegendreQ_hasDerivAt n hx).deriv, (legendre_derivative n x).deriv,
    ferrersLogModel, ← legendrePolynomial_eval, ← legendrePolynomial_first]
  unfold legendreLogModel legendreLogFirst legendreLogSlope
  field_simp [hn]
  linear_combination hW

end

end PersymmetricExtremals.Chains.SineContinuum
