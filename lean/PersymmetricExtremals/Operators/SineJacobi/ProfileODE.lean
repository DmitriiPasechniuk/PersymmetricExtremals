import PersymmetricExtremals.Operators.SineJacobi.ProfileDerivatives

/-! The explicit profile solves the singular ODE with first and second derivatives.
-/
namespace PersymmetricExtremals.Operators.SineJacobi
noncomputable section
open Real Set Filter Topology

/-- The identity `C*((-p^2*s/(2*w)-p^2*c^2/(4*w^3))*H + 2*(p*c/(2*w))*(H₁*((p/2)*q)) +
w*(H₂*((p/2)*q)^2+H₁*(-(p^2/4)*k))) + p^2/(4*s^2)*(C*w*H) =
(C*p^2*q/(2*w))*(k*(1-k^2)*H₂+(1-3*k^2)*H₁-k*H)`.
-/
private theorem profile_transform_algebra (p s c k q w H H₁ H₂ C : ℝ)
    (hw : w ≠ 0) (hws : w^2 = s) (_hs : s ≠ 0) (hskq : s = 2*k*q)
    (htrig : s^2+c^2 = 1) (hq : q^2 = 1-k^2) (hc : c = 1-2*k^2) :
    C*((-p^2*s/(2*w)-p^2*c^2/(4*w^3))*H +
      2*(p*c/(2*w))*(H₁*((p/2)*q)) +
      w*(H₂*((p/2)*q)^2+H₁*(-(p^2/4)*k))) + p^2/(4*s^2)*(C*w*H) =
        (C*p^2*q/(2*w))*(k*(1-k^2)*H₂+(1-3*k^2)*H₁-k*H) := by
  have h0 : -p^2*s/(2*w)-p^2*c^2/(4*w^3)+p^2/(4*s^2)*w = -p^2*w/4 := by
    have hcs : c^2 = 1-s^2 := by linarith
    rw [hcs, ← hws]
    field_simp [hw]
    ring
  have h1 : p^2*c*q/(2*w)-p^2*w*k/4 = p^2*q/(2*w)*(1-3*k^2) := by
    rw [hc]
    field_simp [hw]
    rw [hws, hskq]
    ring
  have h2 : p^2*w*q^2/4 = p^2*q/(2*w)*(k*(1-k^2)) := by
    field_simp [hw]
    rw [hws, hskq, hq]
    ring
  have h3 : -p^2*w/4 = p^2*q/(2*w)*(-k) := by
    field_simp [hw]
    rw [hws, hskq]
    ring
  calc
    _ = C*((-p^2*s/(2*w)-p^2*c^2/(4*w^3)+p^2/(4*s^2)*w)*H +
      (p^2*c*q/(2*w)-p^2*w*k/4)*H₁+(p^2*w*q^2/4)*H₂) := by ring
    _ = _ := by rw [h0, h1, h2, h3]; ring

/-- The identity `sineProfile₂ t + Real.pi^2/(4*sin (Real.pi*t)^2)*sineProfile t = 0`. -/
theorem sineProfile_explicit_ode {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    sineProfile₂ t + Real.pi^2/(4*sin (Real.pi*t)^2)*sineProfile t = 0 := by
  have hw := (profileWeight_pos ht).ne'
  have hws : profileWeight t^2 = sin (Real.pi*t) :=
    Real.sq_sqrt (Real.sqrt_pos.mp (profileWeight_pos ht)).le
  have hs : sin (Real.pi*t) ≠ 0 := (Real.sqrt_pos.mp (profileWeight_pos ht)).ne'
  have hskq : sin (Real.pi*t) = 2*profileModulus t*cos (Real.pi*t/2) := by
    unfold profileModulus
    rw [← sin_two_mul]
    congr 1
    ring
  have hq : cos (Real.pi*t/2)^2 = 1-profileModulus t^2 := by
    unfold profileModulus
    nlinarith [sin_sq_add_cos_sq (Real.pi*t/2)]
  have hc : cos (Real.pi*t) = 1-2*profileModulus t^2 := by
    unfold profileModulus
    conv_lhs => rw [show Real.pi*t = 2*(Real.pi*t/2) by ring, cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (Real.pi*t/2)]
  have halg := profile_transform_algebra Real.pi (sin (Real.pi*t)) (cos (Real.pi*t))
    (profileModulus t) (cos (Real.pi*t/2)) (profileWeight t)
    (ellipticK (profileModulus t)) (ellipticK₁ (profileModulus t))
    (ellipticK₂ (profileModulus t)) (2/(Real.pi*Real.sqrt Real.pi))
    hw hws hs hskq (sin_sq_add_cos_sq _) hq hc
  have hODE := ellipticK_ode (profileModulus_lt_one ht)
  rw [hODE, mul_zero] at halg
  simpa only [sineProfile₂, sineProfile, profileWeight₁, profileWeight₂,
    profileElliptic, profileElliptic₁, profileElliptic₂, profileModulus₁,
    profileModulus₂, profileModulus, profileWeight] using halg

end
end PersymmetricExtremals.Operators.SineJacobi
