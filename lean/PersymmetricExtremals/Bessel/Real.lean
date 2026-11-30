import PersymmetricExtremals.Bessel.ZeroLocation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The entire normalized series is real on the real axis. Its real
restriction and the real parts of its complex derivatives satisfy
the real differential equation.
Source: the real coefficients of the classical normalized Bessel series.
-/
namespace PersymmetricExtremals.Bessel
noncomputable section
open Complex
open scoped ComplexConjugate

/-- Every normalized Bessel coefficient at real order is fixed by conjugation.
-/
theorem coefficient_conj (a : ℝ) (n : ℕ) :
    conj (coefficient (a:ℂ) n)=coefficient (a:ℂ) n := by
  rw [coefficient_formula]
  simp [← Gamma_conj,Complex.conj_ofNat]

/-- The entire normalized Bessel function is real on the real spectral axis.
-/
theorem normalized_conj (a x : ℝ) :
    conj (normalized (a:ℂ) (x:ℂ))=normalized (a:ℂ) (x:ℂ) := by
  have h := (normalized_hasSum (a:ℂ) (x:ℂ)).map Complex.conjCLE Complex.conjCLE.continuous
  change HasSum (fun n => conj (coefficient (a:ℂ) n*(x:ℂ)^n))
    (conj (normalized (a:ℂ) (x:ℂ))) at h
  have hh : HasSum (fun n => coefficient (a:ℂ) n*(x:ℂ)^n)
      (conj (normalized (a:ℂ) (x:ℂ))) := by
    simpa only [_root_.map_mul,_root_.map_pow,coefficient_conj,conj_ofReal] using h
  exact hh.unique (normalized_hasSum (a:ℂ) (x:ℂ))

/-- The real restriction of the entire normalized Bessel function.
-/
def realNormalized (a x : ℝ) : ℝ := (normalized (a:ℂ) (x:ℂ)).re

/-- The real part of the complex first derivative of the normalized Bessel function.
-/
def realSlope (a x : ℝ) : ℝ := (deriv (normalized (a:ℂ)) (x:ℂ)).re

/-- The real part of the complex second derivative of the normalized Bessel function.
-/
def realAcceleration (a x : ℝ) : ℝ := (deriv (deriv (normalized (a:ℂ))) (x:ℂ)).re

/-- The real restriction vanishes exactly when the entire function vanishes there.
-/
theorem realNormalized_zero_iff (a x : ℝ) :
    realNormalized a x=0 ↔ normalized (a:ℂ) (x:ℂ)=0 := by
  have he : normalized (a:ℂ) (x:ℂ)=(realNormalized a x:ℂ) :=
    (Complex.conj_eq_iff_re.mp (normalized_conj a x)).symm
  rw [he,Complex.ofReal_eq_zero]

/-- The declared real slope is the ordinary derivative of the real restriction.
-/
theorem realNormalized_hasDerivAt (a x : ℝ) :
    HasDerivAt (realNormalized a) (realSlope a x) x :=
  (normalized_analytic (a:ℂ) (x:ℂ)).differentiableAt.hasDerivAt.real_of_complex

/-- The declared real acceleration is the derivative of the real slope.
-/
theorem realSlope_hasDerivAt (a x : ℝ) :
    HasDerivAt (realSlope a) (realAcceleration a x) x :=
  (normalized_analytic (a:ℂ) (x:ℂ)).deriv.differentiableAt.hasDerivAt.real_of_complex

/-- The real normalized Bessel function satisfies the real spectral equation.
-/
theorem realNormalized_equation {a : ℝ} (ha : -1<a) (x : ℝ) :
    4*x*realAcceleration a x+4*(a+1)*realSlope a x+realNormalized a x=0 := by
  have h := congrArg Complex.re (normalized_equation (a := (a:ℂ)) (by simpa using ha) (x:ℂ))
  simpa [realAcceleration,realSlope,realNormalized,Complex.mul_re] using h

/-- The complex derivative along the real axis is the real slope itself, embedded in the complex field.
-/
theorem realSlope_complex (a x : ℝ) :
    (realSlope a x:ℂ)=deriv (normalized (a:ℂ)) (x:ℂ) := by
  have he : (fun y : ℝ => (realNormalized a y:ℂ))=fun y : ℝ => normalized (a:ℂ) (y:ℂ) :=
    funext fun y => Complex.conj_eq_iff_re.mp (normalized_conj a y)
  have h := (realNormalized_hasDerivAt a x).ofReal_comp
  rw [he] at h
  exact h.unique ((normalized_analytic (a:ℂ) (x:ℂ)).differentiableAt.hasDerivAt.comp_ofReal)

/-- The real normalized Bessel slope is nonzero at every spectral zero.
-/
theorem realSlope_ne_zero {a x : ℝ} (ha : -1<a) (hx : normalized (a:ℂ) (x:ℂ)=0) :
    realSlope a x≠0 := by
  intro h
  apply normalized_zero_simple (by simpa using ha) hx
  rw [← realSlope_complex,h,Complex.ofReal_zero]

/-- The real Bessel function takes both signs in every neighborhood of each spectral zero.
-/
theorem realNormalized_signs {a x ε : ℝ} (ha : -1<a)
    (hx : normalized (a:ℂ) (x:ℂ)=0) (hε : 0<ε) :
    (∃ u∈Set.Ioo (x-ε) (x+ε),realNormalized a u<0) ∧
      (∃ v∈Set.Ioo (x-ε) (x+ε),0<realNormalized a v) := by
  have hzero : realNormalized a x=0 := (realNormalized_zero_iff a x).mpr hx
  have hder := realNormalized_hasDerivAt a x
  have hne := realSlope_ne_zero ha hx
  have hN : Set.Ioo (x-ε) (x+ε)∈nhds x := Ioo_mem_nhds (by linarith) (by linarith)
  constructor
  · by_contra hn
    have hmin : IsLocalMin (realNormalized a) x := by
      filter_upwards [hN] with y hy
      rw [hzero]
      exact le_of_not_gt (fun h => hn ⟨y,hy,h⟩)
    exact hne (hmin.hasDerivAt_eq_zero hder)
  · by_contra hn
    have hmax : IsLocalMax (realNormalized a) x := by
      filter_upwards [hN] with y hy
      rw [hzero]
      exact le_of_not_gt (fun h => hn ⟨y,hy,h⟩)
    exact hne (hmax.hasDerivAt_eq_zero hder)

end
end PersymmetricExtremals.Bessel
