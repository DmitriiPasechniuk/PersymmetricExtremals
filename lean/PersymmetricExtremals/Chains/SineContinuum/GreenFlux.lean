import PersymmetricExtremals.Chains.SineContinuum.LegendreSymmetry
import PersymmetricExtremals.Chains.SineContinuum.ClosedProfiles

/-! The apparent singular first derivatives cancel in the endpoint flux.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The flux `l' υ_n - l υ_n'` of the eigenfunction against the left solution `l`. -/
def leftFlux (n : ℕ) (t : ℝ) := l₁ t*upsilon n t-l t*upsilon₁ n t
/-- The flux `r' υ_n - r υ_n'` of the eigenfunction against the right solution `r`. -/
def rightFlux (n : ℕ) (t : ℝ) := r₁ t*upsilon n t-r t*upsilon₁ n t

/-- Continuity: `Continuous (upsilon n)`. -/
theorem upsilon_continuous (n : ℕ) : Continuous (upsilon n) := by
  unfold upsilon legendre PersymmetricExtremals.Operators.SineJacobi.profileWeight
  fun_prop

/-- The bound `0 < mu n`. -/
theorem mu_positive (n : ℕ) : 0 < mu n := by unfold mu; positivity

/-- The identity `l t=(2/π)*PersymmetricExtremals.Operators.SineJacobi.profileWeight t*
PersymmetricExtremals.Operators.SineJacobi.ellipticK (PersymmetricExtremals.Operators.SineJacobi.profileModulus t)`.
-/
theorem l_modulus_formula (t : ℝ) :
    l t=(2/π)*PersymmetricExtremals.Operators.SineJacobi.profileWeight t*
      PersymmetricExtremals.Operators.SineJacobi.ellipticK (PersymmetricExtremals.Operators.SineJacobi.profileModulus t) := by
  dsimp [l,PersymmetricExtremals.Operators.SineJacobi.sineProfile,PersymmetricExtremals.Operators.SineJacobi.profileWeight,PersymmetricExtremals.Operators.SineJacobi.profileModulus]
  field_simp [(sqrt_pos.mpr pi_pos).ne']

/-- The identity `l₁ t=(2/π)*(PersymmetricExtremals.Operators.SineJacobi.profileWeight₁ t*
PersymmetricExtremals.Operators.SineJacobi.ellipticK (PersymmetricExtremals.Operators.SineJacobi.profileModulus t)+
PersymmetricExtremals.Operators.SineJacobi.profileWeight t*PersymmetricExtremals.Operators.SineJacobi.ellipticK₁
(PersymmetricExtremals.Operators.SineJacobi.profileModulus t)*PersymmetricExtremals.Operators.SineJacobi.profileModulus₁ t)`.
-/
theorem l₁_modulus_formula (t : ℝ) :
    l₁ t=(2/π)*(PersymmetricExtremals.Operators.SineJacobi.profileWeight₁ t*
      PersymmetricExtremals.Operators.SineJacobi.ellipticK (PersymmetricExtremals.Operators.SineJacobi.profileModulus t)+
      PersymmetricExtremals.Operators.SineJacobi.profileWeight t*PersymmetricExtremals.Operators.SineJacobi.ellipticK₁
        (PersymmetricExtremals.Operators.SineJacobi.profileModulus t)*PersymmetricExtremals.Operators.SineJacobi.profileModulus₁ t) := by
  dsimp [l₁,PersymmetricExtremals.Operators.SineJacobi.sineProfile₁,PersymmetricExtremals.Operators.SineJacobi.profileElliptic,
    PersymmetricExtremals.Operators.SineJacobi.profileElliptic₁]
  field_simp [(sqrt_pos.mpr pi_pos).ne']

/-- The apparent singular first derivatives cancel in the endpoint flux. -/
def regularLeftFlux (n : ℕ) (t : ℝ) : ℝ :=
  (2/π)*√(π*((n:ℝ)+1/2))*sin (π*t)*
    (PersymmetricExtremals.Operators.SineJacobi.ellipticK₁ (PersymmetricExtremals.Operators.SineJacobi.profileModulus t)*
      PersymmetricExtremals.Operators.SineJacobi.profileModulus₁ t*legendre n (cos (π*t))-
      PersymmetricExtremals.Operators.SineJacobi.ellipticK (PersymmetricExtremals.Operators.SineJacobi.profileModulus t)*
        legendre₁ n (cos (π*t))*(-π*sin (π*t)))

/-- The identity `leftFlux n t=regularLeftFlux n t`. -/
theorem leftFlux_regular (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    leftFlux n t=regularLeftFlux n t := by
  have hw : PersymmetricExtremals.Operators.SineJacobi.profileWeight t^2=sin (π*t) :=
    sq_sqrt (sqrt_pos.mp (PersymmetricExtremals.Operators.SineJacobi.profileWeight_pos ht)).le
  rw [leftFlux,l_modulus_formula,l₁_modulus_formula]
  dsimp [upsilon,upsilon₁,regularLeftFlux]
  linear_combination (2/π)*√(π*((n:ℝ)+1/2))*
    (PersymmetricExtremals.Operators.SineJacobi.ellipticK₁ (PersymmetricExtremals.Operators.SineJacobi.profileModulus t)*
      PersymmetricExtremals.Operators.SineJacobi.profileModulus₁ t*legendre n (cos (π*t))-
      PersymmetricExtremals.Operators.SineJacobi.ellipticK (PersymmetricExtremals.Operators.SineJacobi.profileModulus t)*
        legendre₁ n (cos (π*t))*(-π*sin (π*t)))*hw

/-- Continuity: `ContinuousAt (regularLeftFlux n) 0`. -/
theorem regularLeftFlux_continuousAt_zero (n : ℕ) : ContinuousAt (regularLeftFlux n) 0 := by
  have hk : |PersymmetricExtremals.Operators.SineJacobi.profileModulus 0| < 1 := by
    simp [PersymmetricExtremals.Operators.SineJacobi.profileModulus]
  have hK := (PersymmetricExtremals.Operators.SineJacobi.ellipticK_deriv hk).continuousAt.comp
    (PersymmetricExtremals.Operators.SineJacobi.profileModulus_deriv 0).continuousAt
  have hK₁ := (PersymmetricExtremals.Operators.SineJacobi.ellipticK₁_deriv hk).continuousAt.comp
    (PersymmetricExtremals.Operators.SineJacobi.profileModulus_deriv 0).continuousAt
  have hP : ContinuousAt (fun t : ℝ => legendre n (cos (π*t))) 0 := (legendre_derivative n (cos (π*0))).continuousAt.comp (f := fun t : ℝ => cos (π*t)) (x := 0)
    (((hasDerivAt_id (0:ℝ)).const_mul π).cos).continuousAt
  have hP₁ : ContinuousAt (fun t : ℝ => legendre₁ n (cos (π*t))) 0 := (legendre₁_derivative n (cos (π*0))).continuousAt.comp (f := fun t : ℝ => cos (π*t)) (x := 0)
    (((hasDerivAt_id (0:ℝ)).const_mul π).cos).continuousAt
  unfold regularLeftFlux
  exact ((continuousAt_const.mul continuousAt_const).mul
    (by fun_prop : ContinuousAt (fun t : ℝ => sin (π*t)) 0)).mul
      ((hK₁.mul (PersymmetricExtremals.Operators.SineJacobi.profileModulus₁_deriv 0).continuousAt).mul hP |>.sub
        ((hK.mul hP₁).mul (by fun_prop)))

/-- The limit `Tendsto (leftFlux n)
(𝓝[>] (0:ℝ)) (𝓝 0)`.
-/
theorem leftFlux_zero_limit (n : ℕ) : Tendsto (leftFlux n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (regularLeftFlux n) (𝓝[>] (0:ℝ)) (𝓝 (regularLeftFlux n 0)) :=
    (regularLeftFlux_continuousAt_zero n).tendsto.mono_left nhdsWithin_le_nhds
  rw [show regularLeftFlux n 0=0 by simp [regularLeftFlux]] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t ht
  exact (leftFlux_regular n ht).symm

/-- The identity `rightFlux n t=-(-1:ℝ)^n*leftFlux n (1-t)`. -/
theorem rightFlux_reflect (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    rightFlux n t=-(-1:ℝ)^n*leftFlux n (1-t) := by
  have h0 : ((-1:ℝ)^n)^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  dsimp [leftFlux,rightFlux,r,r₁]
  rw [upsilon_reflect,upsilon₁_reflect n ht]
  linear_combination (l₁ (1-t)*upsilon n t+l (1-t)*upsilon₁ n t)*h0

/-- The limit `Tendsto (rightFlux n)
(𝓝[<] (1:ℝ)) (𝓝 0)`.
-/
theorem rightFlux_one_limit (n : ℕ) : Tendsto (rightFlux n) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have h := ((leftFlux_zero_limit n).comp reflect_left).const_mul (-(-1:ℝ)^n)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with t ht
  exact (rightFlux_reflect n ht).symm

/-- The derivative `HasDerivAt (leftFlux n) (mu n*l t*upsilon n t) t`. -/
theorem leftFlux_derivative (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (leftFlux n) (mu n*l t*upsilon n t) t := by
  have hd := ((l₁_derivative ht).mul (upsilon_derivative n ht)).sub
    ((l_derivative ht).mul (upsilon₁_derivative n ht))
  convert hd using 1
  · rfl
  · have hl := l_ode ht
    have hu := upsilon_explicit_ode n ht
    linear_combination -upsilon n t*hl-l t*hu

/-- The derivative `HasDerivAt (rightFlux n) (mu n*r t*upsilon n t) t`. -/
theorem rightFlux_derivative (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (rightFlux n) (mu n*r t*upsilon n t) t := by
  have hd := ((r₁_derivative ht).mul (upsilon_derivative n ht)).sub
    ((r_derivative ht).mul (upsilon₁_derivative n ht))
  convert hd using 1
  · rfl
  · have hr := r_ode ht
    have hu := upsilon_explicit_ode n ht
    linear_combination -upsilon n t*hr-r t*hu

end
end PersymmetricExtremals.Chains.SineContinuum
