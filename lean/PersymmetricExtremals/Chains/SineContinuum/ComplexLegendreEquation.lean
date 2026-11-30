import PersymmetricExtremals.Chains.SineContinuum.FerrersLegendreEquation

/-! The Legendre equation for the complex Neumann integral off the cut. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Polynomial Complex Set Filter
open scoped Topology

private def complexLegendreLog (z : ℂ) : ℂ := (1/2)*Complex.log ((z+1)/(z-1))

private def complexLegendreLogSlope (z : ℂ) : ℂ := 1/(1-z^2)

private theorem legendre_cut_one_sub_sq_ne {z : ℂ} (hz : z ∈ legendreCutDomain) :
    1-z^2 ≠ 0 := by
  have hp : z ≠ 1 := legendreCut_ne_ofReal hz (t:=1) (by norm_num)
  have hm : z ≠ -1 := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      (legendreCut_ne_ofReal hz (t:=-1) (by norm_num))
  rw [show 1-z^2=-(z-1)*(z+1) by ring]
  exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hp))
    (by rwa [← sub_neg_eq_add, sub_ne_zero])

private theorem complexLegendreLog_deriv {z : ℂ} (hz : z ∈ legendreCutDomain) :
    HasDerivAt complexLegendreLog (complexLegendreLogSlope z) z := by
  have hm : z-1 ≠ 0 := sub_ne_zero.mpr (legendreCut_ne_ofReal hz (t:=1) (by norm_num))
  have hp : z+1 ≠ 0 := by
    rw [← sub_neg_eq_add, sub_ne_zero]
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      (legendreCut_ne_ofReal hz (t:=-1) (by norm_num))
  have hR := ((hasDerivAt_id z).add_const (1:ℂ)).div ((hasDerivAt_id z).sub_const (1:ℂ)) hm
  have h := ((Complex.hasDerivAt_log (complexLegendreRatio_inSlit hz)).comp z hR).const_mul (1/2:ℂ)
  have hh : HasDerivAt complexLegendreLog _ z := h
  apply hh.congr_deriv
  dsimp [complexLegendreLogSlope,id]
  field_simp [hm,hp,legendre_cut_one_sub_sq_ne hz]
  ring

private theorem complexLegendreSlope_deriv {z : ℂ} (hz : z ∈ legendreCutDomain) :
    HasDerivAt complexLegendreLogSlope (2*z/(1-z^2)^2) z := by
  have h := (hasDerivAt_const z (1:ℂ)).div (((hasDerivAt_id z).pow 2).const_sub 1)
    (legendre_cut_one_sub_sq_ne hz)
  have hh : HasDerivAt complexLegendreLogSlope _ z := h
  apply hh.congr_deriv
  dsimp [id]
  ring

private theorem complex_legendre_differential_eval (p : Polynomial ℝ) (eig : ℝ) (z : ℂ) :
    ((legendreDifferential eig p).map Complex.ofRealHom).eval z =
      (1-z^2)*((p.map Complex.ofRealHom).derivative.derivative).eval z -
      2*z*((p.map Complex.ofRealHom).derivative).eval z +
      (eig:ℂ)*(p.map Complex.ofRealHom).eval z := by
  simp [legendreDifferential, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.derivative_map, Complex.ofRealHom]

theorem complexLegendreQ_equation (n : ℕ) {z : ℂ} (hz : z ∈ legendreCutDomain) :
    (1-z^2)*deriv (deriv (complexLegendreQ n)) z -
      2*z*deriv (complexLegendreQ n) z + (n:ℂ)*(n+1)*complexLegendreQ n z = 0 := by
  let p := (legendrePolynomial n).map Complex.ofRealHom
  let w := (legendreLogRemainder n).map Complex.ofRealHom
  let L (z : ℂ) := p.eval z*complexLegendreLog z-w.eval z
  let L₁ (z : ℂ) := p.derivative.eval z*complexLegendreLog z+p.eval z*complexLegendreLogSlope z-w.derivative.eval z
  let L₂ (z : ℂ) :=
    p.derivative.derivative.eval z*complexLegendreLog z+
      2*p.derivative.eval z*complexLegendreLogSlope z+p.eval z*(2*z/(1-z^2)^2)-
        w.derivative.derivative.eval z
  have h_eq (x : ℂ) (hx : x ∈ legendreCutDomain) : complexLegendreQ n x = L x := by
    rw [complexLegendreQ_logarithm n hx]
    unfold L p w complexLegendreLog complexLegendre
    ring
  have hFirst (x : ℂ) (hx : x ∈ legendreCutDomain) : HasDerivAt (complexLegendreQ n) (L₁ x) x := by
    have hder : HasDerivAt L (L₁ x) x :=
      ((p.hasDerivAt x).mul (complexLegendreLog_deriv hx)).sub (w.hasDerivAt x)
    exact hder.congr_of_eventuallyEq
      ((show ∀ᶠ t in 𝓝 x, t ∈ legendreCutDomain from legendreCutDomain_isOpen.mem_nhds hx).mono
        (fun t ht => h_eq t ht))
  have hSecond : HasDerivAt L₁ (L₂ z) z := by
    have h := (((p.derivative.hasDerivAt z).mul (complexLegendreLog_deriv hz)).add
      ((p.hasDerivAt z).mul (complexLegendreSlope_deriv hz))).sub (w.derivative.hasDerivAt z)
    have hh : HasDerivAt L₁ _ z := h
    apply hh.congr_deriv
    unfold L₂
    ring
  have hSecondQ := (hSecond.congr_of_eventuallyEq
    ((show ∀ᶠ x in 𝓝 z, x ∈ legendreCutDomain from legendreCutDomain_isOpen.mem_nhds hz).mono
      fun x hx => (hFirst x hx).deriv)).deriv
  rw [(hFirst z hz).deriv, hSecondQ, h_eq z hz]
  have hp := congrArg (fun P : Polynomial ℝ => (P.map Complex.ofRealHom).eval z)
    (legendreDifferential_firstKind n)
  have hw := congrArg (fun P : Polynomial ℝ => (P.map Complex.ofRealHom).eval z)
    (remainderEquation n)
  simp only [complex_legendre_differential_eval, Polynomial.map_zero, eval_zero,
    Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map, eval_mul, eval_C] at hp hw
  change (1-z^2)*p.derivative.derivative.eval z - 2*z*p.derivative.eval z +
    (legendreEigenvalue n:ℂ)*p.eval z = 0 at hp
  change (1-z^2)*w.derivative.derivative.eval z - 2*z*w.derivative.eval z +
    (legendreEigenvalue n:ℂ)*w.eval z = 2*p.derivative.eval z at hw
  unfold legendreEigenvalue at hp hw
  push_cast at hp hw
  unfold L L₁ L₂ complexLegendreLogSlope
  field_simp [legendre_cut_one_sub_sq_ne hz]
  linear_combination (1-z^2)*(complexLegendreLog z*hp-hw)

end

end PersymmetricExtremals.Chains.SineContinuum
