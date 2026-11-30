import PersymmetricExtremals.Jacobi.FiniteSpectrum
import PersymmetricExtremals.Jacobi.AnalyticStability

/-! The real scaled Jacobi polynomial has an explicit derivative.
Its embedded real slope is its complex derivative, and
the derivative Mehler--Heine theorem gives the Bessel slope limit.
Source: polynomial differentiation, the complex-to-real chain rule and the compact-uniform derivative limit.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Complex Polynomial Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The real derivative of the squared-edge Jacobi polynomial.
-/
def scaledRealSlope (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (shiftedPolynomial a b n).derivative.eval (x/(4*(n:ℝ)^2))/(4*(n:ℝ)^2)

/-- The declared finite scaled real slope is the ordinary derivative.
-/
theorem scaledReal_hasDerivAt (a b : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (scaledReal a b n) (scaledRealSlope a b n x) x := by
  have harg := (hasDerivAt_id x).div_const (4*(n:ℝ)^2)
  have h := ((shiftedPolynomial a b n).hasDerivAt (x/(4*(n:ℝ)^2))).comp x harg
  have he : scaledReal a b n=fun t => (shiftedPolynomial a b n).eval (t/(4*(n:ℝ)^2)) :=
    funext fun t => scaledReal_eq_shifted a b t n
  rw [he]
  convert h using 1
  · rfl
  · dsimp [scaledRealSlope]
    ring

/-- The real scaled Jacobi function embedded in the complex field is the complex finite function on the real axis.
-/
theorem scaledReal_complex (a b x : ℝ) (n : ℕ) :
    (scaledReal a b n x:ℂ)=normalized (a:ℂ) (b:ℂ) n (1-(x:ℂ)/(2*(n:ℂ)^2)) := by
  have h := Complex.conj_eq_iff_re.mp (normalized_conj a b (1-x/(2*(n:ℝ)^2)) n)
  change (scaledReal a b n x:ℂ)=normalized (a:ℂ) (b:ℂ) n ((1-x/(2*(n:ℝ)^2):ℝ):ℂ) at h
  convert h using 1
  push_cast
  rfl

/-- The real scaled slope, embedded in the complex field, is the complex derivative of the finite Mehler--Heine function.
-/
theorem scaledRealSlope_complex (a b x : ℝ) (n : ℕ) :
    (scaledRealSlope a b n x:ℂ)=
      deriv (fun z : ℂ => normalized (a:ℂ) (b:ℂ) n (1-z/(2*(n:ℂ)^2))) (x:ℂ) := by
  have he : (fun t : ℝ => (scaledReal a b n t:ℂ))=
      fun t : ℝ => normalized (a:ℂ) (b:ℂ) n (1-(t:ℂ)/(2*(n:ℂ)^2)) :=
    funext fun t => scaledReal_complex a b t n
  have hR := (scaledReal_hasDerivAt a b n x).ofReal_comp
  rw [he] at hR
  have harg : DifferentiableAt ℂ (fun z : ℂ => 1-z/(2*(n:ℂ)^2)) (x:ℂ) := by fun_prop
  have hC := ((normalized_analytic (a:ℂ) (b:ℂ) n (1-(x:ℂ)/(2*(n:ℂ)^2))).differentiableAt.comp (x:ℂ) harg).hasDerivAt.comp_ofReal
  exact hR.unique hC

/-- The real scaled Jacobi slopes converge to the real Bessel slope at every real spectral point.
-/
theorem scaledRealSlope_tendsto {a b : ℝ} (ha : -1<a) (x : ℝ) :
    Tendsto (fun n : ℕ => scaledRealSlope a b n x) atTop (𝓝 (PersymmetricExtremals.Bessel.realSlope a x)) := by
  have h := (tendstoLocallyUniformlyOn_univ.mpr
    (mehler_heine_deriv_locallyUniform (a := (a:ℂ)) (b := (b:ℂ)) (by simpa using ha))).tendsto_at (mem_univ (x:ℂ))
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp h
  have he (n : ℕ) : (deriv (fun z : ℂ => normalized (a:ℂ) (b:ℂ) n (1-z/(2*(n:ℂ)^2))) (x:ℂ)).re=
      scaledRealSlope a b n x := by rw [← scaledRealSlope_complex,Complex.ofReal_re]
  simpa only [Function.comp_def,he,PersymmetricExtremals.Bessel.realSlope] using hRe

end
end PersymmetricExtremals.Jacobi
