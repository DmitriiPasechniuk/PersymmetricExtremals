import PersymmetricExtremals.Chains.SineJacobi.Profile
import PersymmetricExtremals.Operators.SineJacobi.ProfileODE

/-! The left and right zero-energy solutions, the potential, the Wronskian and the Green
kernel of the sine continuum.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The left zero-energy solution `l = √π · sineProfile`. -/
def l (t : ℝ) : ℝ := sqrt π*PersymmetricExtremals.Operators.SineJacobi.sineProfile t
/-- The first derivative of `l`. -/
def l₁ (t : ℝ) : ℝ := sqrt π*PersymmetricExtremals.Operators.SineJacobi.sineProfile₁ t
/-- The second derivative of `l`. -/
def l₂ (t : ℝ) : ℝ := sqrt π*PersymmetricExtremals.Operators.SineJacobi.sineProfile₂ t
/-- The right zero-energy solution `r(t) = l(1 - t)`. -/
def r (t : ℝ) : ℝ := l (1-t)
/-- The first derivative of `r`. -/
def r₁ (t : ℝ) : ℝ := -l₁ (1-t)
/-- The second derivative of `r`. -/
def r₂ (t : ℝ) : ℝ := l₂ (1-t)
/-- The potential `π² / (4 sin² (π t))`. -/
def potential (t : ℝ) : ℝ := π^2/(4*sin (π*t)^2)
/-- The Wronskian `l' r - l r'`. -/
def wronskian (t : ℝ) : ℝ := l₁ t*r t-l t*r₁ t
/-- The Green kernel `G(t, s) = l(min t s) r(max t s) / 2`. -/
def green (t s : ℝ) : ℝ := (1/2)*l (min t s)*r (max t s)

/-- Membership: `1-t ∈ Ioo (0:ℝ) 1`. -/
theorem reflect_mem {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 1-t ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [ht.2],by linarith [ht.1]⟩

/-- The identity `l t=(2/π)*sqrt (sin (π*t))*SineJacobi.ellipticK (sin (π*t/2)^2)`. -/
theorem l_formula (t : ℝ) :
    l t=(2/π)*sqrt (sin (π*t))*SineJacobi.ellipticK (sin (π*t/2)^2) := by
  rw [SineJacobi.ellipticK_square]
  dsimp [l,PersymmetricExtremals.Operators.SineJacobi.sineProfile]
  field_simp [(sqrt_pos.mpr pi_pos).ne']

/-- The bound `0 < l t`. -/
theorem l_positive {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < l t :=
  mul_pos (sqrt_pos.mpr pi_pos) (PersymmetricExtremals.Operators.SineJacobi.sineProfile_pos ht)
/-- The bound `0 < r t`. -/
theorem r_positive {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < r t := l_positive (reflect_mem ht)

/-- The derivative `HasDerivAt l (l₁ t) t`. -/
theorem l_derivative {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt l (l₁ t) t :=
  (PersymmetricExtremals.Operators.SineJacobi.sineProfile_deriv ht).const_mul _
/-- The derivative `HasDerivAt l₁ (l₂ t) t`. -/
theorem l₁_derivative {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt l₁ (l₂ t) t :=
  (PersymmetricExtremals.Operators.SineJacobi.sineProfile₁_deriv ht).const_mul _

/-- The derivative `HasDerivAt r (r₁ t) t`. -/
theorem r_derivative {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt r (r₁ t) t := by
  have hd := (l_derivative (reflect_mem ht)).comp t ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
  convert hd using 1
  · funext u; rfl
  · dsimp [r₁]; ring

/-- The derivative `HasDerivAt r₁ (r₂ t) t`. -/
theorem r₁_derivative {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt r₁ (r₂ t) t := by
  have hd := ((l₁_derivative (reflect_mem ht)).comp t
    ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))).neg
  convert hd using 1
  · funext u; rfl
  · dsimp [r₂]; ring

/-- The identity `l₂ t+potential t*l t=0`. -/
theorem l_ode {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : l₂ t+potential t*l t=0 := by
  have hd := PersymmetricExtremals.Operators.SineJacobi.sineProfile_explicit_ode ht
  dsimp [l₂,potential,l]
  linear_combination sqrt π*hd

/-- The identity `potential (1-t)=potential t`. -/
theorem potential_reflect (t : ℝ) : potential (1-t)=potential t := by
  dsimp [potential]
  rw [show π*(1-t)=π-π*t by ring,sin_pi_sub]

/-- The identity `r₂ t+potential t*r t=0`. -/
theorem r_ode {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : r₂ t+potential t*r t=0 := by
  have hd := l_ode (reflect_mem ht)
  rw [potential_reflect] at hd
  exact hd

/-- The derivative `HasDerivAt wronskian 0 t`. -/
theorem wronskian_derivative {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt wronskian 0 t := by
  have hd := ((l₁_derivative ht).mul (r_derivative ht)).sub
    ((l_derivative ht).mul (r₁_derivative ht))
  convert hd using 1
  · rfl
  · linear_combination -r t*l_ode ht+l t*r_ode ht

/-- The identity `wronskian t=wronskian (1/2)`. -/
theorem wronskian_constant {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    wronskian t=wronskian (1/2) := by
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (wronskian_derivative ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (wronskian_derivative ht).deriv)
  exact (hc t ht).trans (hc (1/2) (by norm_num)).symm

/-- The identity `SineJacobi.phi t=l t*r t`. -/
theorem phi_product (t : ℝ) : SineJacobi.phi t=l t*r t := by
  dsimp [SineJacobi.phi,PersymmetricExtremals.Operators.SineJacobi.sineDensity,PersymmetricExtremals.Operators.SineJacobi.profileProduct,l,r]
  linear_combination -(PersymmetricExtremals.Operators.SineJacobi.sineProfile t*PersymmetricExtremals.Operators.SineJacobi.sineProfile (1-t))*
    (sq_sqrt pi_pos.le)

/-- The identity `2*green t t=SineJacobi.phi t`. -/
theorem green_diagonal (t : ℝ) : 2*green t t=SineJacobi.phi t := by
  rw [phi_product]
  simp only [green,min_self,max_self]
  ring

/-- The limit `Tendsto (fun t => l
t/sqrt t) (𝓝[>] (0:ℝ)) (𝓝 (sqrt π))`.
-/
theorem l_boundary : Tendsto (fun t => l t/sqrt t) (𝓝[>] (0:ℝ)) (𝓝 (sqrt π)) := by
  have hd := (tendsto_const_nhds (x := sqrt π)).mul PersymmetricExtremals.Operators.SineJacobi.sineProfile_boundary
  simpa only [mul_one,l,mul_div_assoc] using hd

end
end PersymmetricExtremals.Chains.SineContinuum
