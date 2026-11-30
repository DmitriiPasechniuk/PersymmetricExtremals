import PersymmetricExtremals.Operators.SineJacobi.EllipticODE
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The first/second elliptic-integral relation is proved by an integration-by-parts boundary
term, using the derivative integral `ellipticK₁`.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open PersymmetricExtremals.Operators.SineJacobi Set Real MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The complete second elliptic integral, in the modulus convention of PersymmetricExtremals.Operators. -/
def ellipticE (k : ℝ) : ℝ := ∫ θ in (0:ℝ)..(π/2), sqrt (1-k^2*sin θ^2)
/-- The derivative of the complete elliptic integral of the second kind, written through
`ellipticK` and its derivative `ellipticK₁`. -/
def ellipticE₁ (k : ℝ) : ℝ := (1-k^2)*ellipticK₁ k-k*ellipticK k

/-- The boundary term of the integration by parts. -/
private def boundary (k θ : ℝ) : ℝ := sin θ*cos θ/sqrt (1-k^2*sin θ^2)
/-- The `θ`-derivative of the boundary term.
-/
private def boundary₁ (k θ : ℝ) : ℝ :=
  (cos θ^2-sin θ^2)/sqrt (1-k^2*sin θ^2)+
    k^2*sin θ^2*cos θ^2/sqrt (1-k^2*sin θ^2)^3

/-- The derivative `HasDerivAt (boundary k) (boundary₁ k θ) θ`. -/
private theorem boundary_derivative (k θ : ℝ) (hk : |k| < 1) :
    HasDerivAt (boundary k) (boundary₁ k θ) θ := by
  have hd : HasDerivAt (fun θ : ℝ => 1-k^2*sin θ^2) (-2*k^2*sin θ*cos θ) θ := by
    convert (hasDerivAt_const θ (1:ℝ)).sub (((hasDerivAt_sin θ).pow 2).const_mul (k^2)) using 1
    ring
  have hp := elliptic_den_pos k θ hk
  have hr := hd.sqrt hp.ne'
  have hs := (sqrt_pos.mpr hp).ne'
  have hb := ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).div hr hs
  convert hb using 1
  · rfl
  · dsimp [boundary₁]
    field_simp
    ring

/-- Continuity: `Continuous (boundary₁ k)`. -/
private theorem boundary₁_continuous (k : ℝ) (hk : |k| < 1) : Continuous (boundary₁ k) := by
  have hs (θ : ℝ) : sqrt (1-k^2*sin θ^2) ≠ 0 := (sqrt_pos.mpr (elliptic_den_pos k θ hk)).ne'
  exact ((by fun_prop : Continuous (fun θ => cos θ^2-sin θ^2)).div (by fun_prop) hs).add
    ((by fun_prop : Continuous (fun θ => k^2*sin θ^2*cos θ^2)).div (by fun_prop)
      (fun θ => pow_ne_zero 3 (hs θ)))

/-- The identity `(∫ θ in (0:ℝ)..(π/2), boundary₁ k θ)=0`. -/
private theorem boundary_integral (k : ℝ) (hk : |k| < 1) :
    (∫ θ in (0:ℝ)..(π/2), boundary₁ k θ)=0 := by
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => boundary_derivative k θ hk)
    ((boundary₁_continuous k hk).intervalIntegrable (μ := volume) 0 (π/2))
  simpa [boundary] using hb

/-- The pointwise integrand identity behind the elliptic-integral relation.
-/
private theorem integrand_identity (k θ : ℝ) (hk : |k| < 1) :
    sqrt (1-k^2*sin θ^2)=
      (1-k^2)*(ellipticIntegrand k θ+k*ellipticIntegrand₁ k θ)+k^2*boundary₁ k θ := by
  have hp := elliptic_den_pos k θ hk
  have hs := (sqrt_pos.mpr hp).ne'
  have hr := sq_sqrt hp.le
  have hc : cos θ^2=1-sin θ^2 := by nlinarith [sin_sq_add_cos_sq θ]
  dsimp [ellipticIntegrand,ellipticIntegrand₁,boundary₁]
  rw [hc]
  generalize sin θ=s at hs hr ⊢
  generalize sqrt (1-k^2*s^2)=r at hs hr ⊢
  field_simp [hs]
  rw [show r^4=(r^2)^2 by ring,hr]
  ring

/-- The first/second elliptic-integral relation, proved by an integration-by-parts
boundary term using the derivative integral `ellipticK₁`.

The identity `ellipticE k=(1-k^2)*(ellipticK k+k*ellipticK₁ k)`.
-/
theorem ellipticE_eq (k : ℝ) (hk : |k| < 1) :
    ellipticE k=(1-k^2)*(ellipticK k+k*ellipticK₁ k) := by
  have hi : IntervalIntegrable (ellipticIntegrand k) volume 0 (π/2) :=
    (elliptic_integrand_continuous k hk).intervalIntegrable 0 (π/2)
  have hi₁ := (ellipticIntegrand₁_continuous k hk).intervalIntegrable (μ := volume) 0 (π/2)
  have hb := (boundary₁_continuous k hk).intervalIntegrable (μ := volume) 0 (π/2)
  have he : ellipticE k=∫ θ in (0:ℝ)..(π/2),
      (1-k^2)*(ellipticIntegrand k θ+k*ellipticIntegrand₁ k θ)+k^2*boundary₁ k θ := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact integrand_identity k θ hk
  rw [he,intervalIntegral.integral_add ((hi.add (hi₁.const_mul k)).const_mul _) (hb.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hi (hi₁.const_mul k),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,boundary_integral k hk,
    mul_zero,add_zero]
  rfl

/-- Continuity: `Continuous ellipticE`. -/
theorem ellipticE_continuous : Continuous ellipticE := by
  let F : ℝ → ℝ → ℝ := fun k θ => sqrt (1-k^2*sin θ^2)
  have hc : Continuous F.uncurry := by fun_prop
  have hi := continuous_parametric_integral_of_continuous (μ := volume) hc
    (isCompact_Icc (a := (0:ℝ)) (b := π/2))
  have he : ellipticE=(fun k => ∫ θ in Icc (0:ℝ) (π/2), sqrt (1-k^2*sin θ^2)) := by
    funext k
    rw [ellipticE,intervalIntegral.integral_of_le (half_pos pi_pos).le,integral_Icc_eq_integral_Ioc]
  rw [he]
  exact hi

/-- The identity `ellipticE 1=1`. -/
theorem ellipticE_one : ellipticE 1=1 := by
  have he : ellipticE 1=∫ θ in (0:ℝ)..(π/2), cos θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (half_pos pi_pos).le] at hθ
    change sqrt (1-1^2*sin θ^2)=cos θ
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1,pi_pos],hθ.2⟩
    have ht : 1-1^2*sin θ^2=cos θ^2 := by nlinarith [sin_sq_add_cos_sq θ]
    rw [ht,sqrt_sq hc]
  rw [he,integral_cos]
  simp

/-- The derivative `HasDerivAt ellipticE (ellipticE₁ k) k`. -/
theorem ellipticE_derivative {k : ℝ} (hk : |k| < 1) : HasDerivAt ellipticE (ellipticE₁ k) k := by
  have hd := ((hasDerivAt_const k (1:ℝ)).sub ((hasDerivAt_id k).pow 2)).mul
    ((ellipticK_deriv hk).add ((hasDerivAt_id k).mul (ellipticK₁_deriv hk)))
  have he : ellipticE =ᶠ[𝓝 k] (fun k => (1-k^2)*(ellipticK k+k*ellipticK₁ k)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hk)] with u hu
    exact ellipticE_eq u (abs_lt.mpr hu)
  have hd' := hd.congr_of_eventuallyEq he
  convert hd' using 1
  dsimp [ellipticE₁]
  linear_combination -(ellipticK_ode hk)

/-- The identity `ellipticE k-ellipticK k=k*ellipticE₁ k`. -/
theorem ellipticE_difference (k : ℝ) (hk : |k| < 1) :
    ellipticE k-ellipticK k=k*ellipticE₁ k := by
  rw [ellipticE_eq k hk]
  dsimp [ellipticE₁]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
