import PersymmetricExtremals.Operators.SineJacobi.Profile
import PersymmetricExtremals.Operators.Analysis.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Elliptic Derivatives.
-/
namespace PersymmetricExtremals.Operators.SineJacobi
noncomputable section
open Real Set

/-- The integrand `(1 - k² sin² θ)^{-1/2}` of the complete elliptic integral `K(k)`. -/
def ellipticIntegrand (k theta : ℝ) : ℝ := 1/Real.sqrt (1-k^2*sin theta^2)
/-- The `k`-derivative of the elliptic integrand. -/
def ellipticIntegrand₁ (k theta : ℝ) : ℝ :=
  k*sin theta^2/Real.sqrt (1-k^2*sin theta^2)^3
/-- The second `k`-derivative of the elliptic integrand.
-/
def ellipticIntegrand₂ (k theta : ℝ) : ℝ :=
  sin theta^2/Real.sqrt (1-k^2*sin theta^2)^3 +
    3*k^2*sin theta^4/Real.sqrt (1-k^2*sin theta^2)^5
/-- The derivative `K'(k)`, as the integral of the differentiated integrand.
-/
def ellipticK₁ (k : ℝ) : ℝ := ∫ theta in (0:ℝ)..(Real.pi/2), ellipticIntegrand₁ k theta
/-- The second derivative `K''(k)`, as the integral of the twice differentiated integrand.
-/
def ellipticK₂ (k : ℝ) : ℝ := ∫ theta in (0:ℝ)..(Real.pi/2), ellipticIntegrand₂ k theta

/-- The bound `0 < 1-k^2*sin theta^2`. -/
theorem elliptic_den_pos (k theta : ℝ) (hk : |k| < 1) : 0 < 1-k^2*sin theta^2 := by
  have hp : 0 < 1-k^2 := by have hb := abs_lt.mp hk; nlinarith
  exact lt_of_lt_of_le hp (elliptic_den_lower k theta)

/-- The derivative `HasDerivAt (fun u => ellipticIntegrand u theta)
(ellipticIntegrand₁ k theta) k`.
-/
theorem ellipticIntegrand_deriv (k theta : ℝ) (hk : |k| < 1) :
    HasDerivAt (fun u => ellipticIntegrand u theta) (ellipticIntegrand₁ k theta) k := by
  have hd : HasDerivAt (fun u : ℝ => 1-u^2*sin theta^2) (-2*k*sin theta^2) k := by
    convert (hasDerivAt_const k (1:ℝ)).sub (((hasDerivAt_id k).pow 2).mul_const (sin theta^2)) using 1
    · funext u; simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]; ring
  have hp := elliptic_den_pos k theta hk
  have hr := hd.sqrt hp.ne'
  have hs := (Real.sqrt_pos.mpr hp).ne'
  have hb := (hasDerivAt_const k (1:ℝ)).div hr hs
  convert hb using 1
  · rfl
  · unfold ellipticIntegrand₁
    simp only [one_mul]
    generalize Real.sqrt (1-k^2*sin theta^2) = r at hs ⊢
    field_simp [hs]
    ring

/-- The derivative `HasDerivAt (fun u => ellipticIntegrand₁ u theta)
(ellipticIntegrand₂ k theta) k`.
-/
theorem ellipticIntegrand₁_deriv (k theta : ℝ) (hk : |k| < 1) :
    HasDerivAt (fun u => ellipticIntegrand₁ u theta) (ellipticIntegrand₂ k theta) k := by
  have hd : HasDerivAt (fun u : ℝ => 1-u^2*sin theta^2) (-2*k*sin theta^2) k := by
    convert (hasDerivAt_const k (1:ℝ)).sub (((hasDerivAt_id k).pow 2).mul_const (sin theta^2)) using 1
    · funext u; simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]; ring
  have hp := elliptic_den_pos k theta hk
  have hr := hd.sqrt hp.ne'
  have hs := (Real.sqrt_pos.mpr hp).ne'
  have hb := ((hasDerivAt_id k).mul_const (sin theta^2)).div (hr.pow 3) (pow_ne_zero 3 hs)
  convert hb using 1
  · rfl
  · unfold ellipticIntegrand₂
    simp only [Pi.pow_apply, id_eq, one_mul]
    generalize Real.sqrt (1-k^2*sin theta^2) = r at hs ⊢
    field_simp [hs]
    ring

/-- Continuity: `Continuous (ellipticIntegrand₁ k)`. -/
theorem ellipticIntegrand₁_continuous (k : ℝ) (hk : |k| < 1) :
    Continuous (ellipticIntegrand₁ k) := by
  unfold ellipticIntegrand₁
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro theta
  exact pow_ne_zero 3 (Real.sqrt_pos.mpr (elliptic_den_pos k theta hk)).ne'

/-- Continuity: `Continuous (ellipticIntegrand₂ k)`. -/
theorem ellipticIntegrand₂_continuous (k : ℝ) (hk : |k| < 1) :
    Continuous (ellipticIntegrand₂ k) := by
  unfold ellipticIntegrand₂
  apply Continuous.add
  · apply Continuous.div (by fun_prop) (by fun_prop)
    intro theta
    exact pow_ne_zero 3 (Real.sqrt_pos.mpr (elliptic_den_pos k theta hk)).ne'
  · apply Continuous.div (by fun_prop) (by fun_prop)
    intro theta
    exact pow_ne_zero 5 (Real.sqrt_pos.mpr (elliptic_den_pos k theta hk)).ne'

/-- Continuity on a set: `ContinuousOn ellipticIntegrand₁.uncurry (Icc (-r) r ×ˢ Icc
(0:ℝ) (Real.pi/2))`.
-/
theorem ellipticIntegrand₁_rectangle {r : ℝ} (hr : r < 1) :
    ContinuousOn ellipticIntegrand₁.uncurry (Icc (-r) r ×ˢ Icc (0:ℝ) (Real.pi/2)) := by
  unfold ellipticIntegrand₁ Function.uncurry
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro p hp
  have hk : |p.1| < 1 := (abs_le.mpr hp.1).trans_lt hr
  exact pow_ne_zero 3 (Real.sqrt_pos.mpr (elliptic_den_pos _ _ hk)).ne'

/-- Continuity on a set: `ContinuousOn ellipticIntegrand₂.uncurry (Icc (-r) r ×ˢ Icc
(0:ℝ) (Real.pi/2))`.
-/
theorem ellipticIntegrand₂_rectangle {r : ℝ} (hr : r < 1) :
    ContinuousOn ellipticIntegrand₂.uncurry (Icc (-r) r ×ˢ Icc (0:ℝ) (Real.pi/2)) := by
  unfold ellipticIntegrand₂ Function.uncurry
  apply ContinuousOn.add
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro p hp
    have hk : |p.1| < 1 := (abs_le.mpr hp.1).trans_lt hr
    exact pow_ne_zero 3 (Real.sqrt_pos.mpr (elliptic_den_pos _ _ hk)).ne'
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro p hp
    have hk : |p.1| < 1 := (abs_le.mpr hp.1).trans_lt hr
    exact pow_ne_zero 5 (Real.sqrt_pos.mpr (elliptic_den_pos _ _ hk)).ne'

/-- The derivative `HasDerivAt ellipticK (ellipticK₁ k) k`. -/
theorem ellipticK_deriv {k : ℝ} (hk : |k| < 1) : HasDerivAt ellipticK (ellipticK₁ k) k := by
  let r := (|k|+1)/2
  have hr : r < 1 := by dsimp [r]; linarith
  have hkr : |k| < r := by dsimp [r]; linarith
  have hx : k ∈ Ioo (-r) r := abs_lt.mp hkr
  exact Analysis.hasDerivAt_integral_rectangle ellipticIntegrand ellipticIntegrand₁
    hx (half_pos pi_pos).le
    (by
      intro u hu
      exact (elliptic_integrand_continuous u ((abs_le.mpr hu).trans_lt hr)).continuousOn)
    (ellipticIntegrand₁_rectangle hr)
    (by intro u hu theta _; exact ellipticIntegrand_deriv u theta ((abs_le.mpr hu).trans_lt hr))

/-- The derivative `HasDerivAt ellipticK₁ (ellipticK₂ k) k`. -/
theorem ellipticK₁_deriv {k : ℝ} (hk : |k| < 1) : HasDerivAt ellipticK₁ (ellipticK₂ k) k := by
  let r := (|k|+1)/2
  have hr : r < 1 := by dsimp [r]; linarith
  have hkr : |k| < r := by dsimp [r]; linarith
  have hx : k ∈ Ioo (-r) r := abs_lt.mp hkr
  exact Analysis.hasDerivAt_integral_rectangle ellipticIntegrand₁ ellipticIntegrand₂
    hx (half_pos pi_pos).le
    (by
      intro u hu
      exact (ellipticIntegrand₁_continuous u ((abs_le.mpr hu).trans_lt hr)).continuousOn)
    (ellipticIntegrand₂_rectangle hr)
    (by intro u hu theta _; exact ellipticIntegrand₁_deriv u theta ((abs_le.mpr hu).trans_lt hr))

end
end PersymmetricExtremals.Operators.SineJacobi
