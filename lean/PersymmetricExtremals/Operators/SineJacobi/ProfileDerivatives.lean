import PersymmetricExtremals.Operators.SineJacobi.EllipticODE

/-! Profile Derivatives.
-/
namespace PersymmetricExtremals.Operators.SineJacobi
noncomputable section
open Real Set

/-- The weight `√(sin (π t))`. -/
def profileWeight (t : ℝ) := Real.sqrt (sin (Real.pi*t))
/-- The derivative of `√(sin (π t))`. -/
def profileWeight₁ (t : ℝ) := Real.pi*cos (Real.pi*t)/(2*profileWeight t)
/-- The second derivative of `√(sin (π t))`.
-/
def profileWeight₂ (t : ℝ) :=
  -Real.pi^2*sin (Real.pi*t)/(2*profileWeight t) -
    Real.pi^2*cos (Real.pi*t)^2/(4*profileWeight t^3)
/-- The elliptic modulus `sin (π t / 2)` of the profile. -/
def profileModulus (t : ℝ) := sin (Real.pi*t/2)
/-- The derivative of the elliptic modulus. -/
def profileModulus₁ (t : ℝ) := (Real.pi/2)*cos (Real.pi*t/2)
/-- The second derivative of the elliptic modulus. -/
def profileModulus₂ (t : ℝ) := -(Real.pi^2/4)*sin (Real.pi*t/2)
/-- The complete elliptic integral `K` at the profile modulus. -/
def profileElliptic (t : ℝ) := ellipticK (profileModulus t)
/-- The derivative of `t ↦ K(sin (π t / 2))`.
-/
def profileElliptic₁ (t : ℝ) := ellipticK₁ (profileModulus t)*profileModulus₁ t
/-- The second derivative of `t ↦ K(sin (π t / 2))`.
-/
def profileElliptic₂ (t : ℝ) :=
  ellipticK₂ (profileModulus t)*profileModulus₁ t^2 +
    ellipticK₁ (profileModulus t)*profileModulus₂ t
/-- The derivative of the sine profile.
-/
def sineProfile₁ (t : ℝ) := (2/(Real.pi*Real.sqrt Real.pi))*
  (profileWeight₁ t*profileElliptic t+profileWeight t*profileElliptic₁ t)
/-- The second derivative of the sine profile.
-/
def sineProfile₂ (t : ℝ) := (2/(Real.pi*Real.sqrt Real.pi))*
  (profileWeight₂ t*profileElliptic t+2*profileWeight₁ t*profileElliptic₁ t+
    profileWeight t*profileElliptic₂ t)

/-- The bound `0 < profileWeight t`. -/
theorem profileWeight_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < profileWeight t := by
  apply Real.sqrt_pos.mpr
  exact sin_pos_of_mem_Ioo ⟨mul_pos pi_pos ht.1, by nlinarith [pi_pos, ht.2]⟩

/-- The bound `|profileModulus t| < 1`. -/
theorem profileModulus_lt_one {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : |profileModulus t| < 1 := by
  have hh : Real.pi*t/2 ∈ Ioo (0:ℝ) (Real.pi/2) :=
    ⟨half_pos (mul_pos pi_pos ht.1), by nlinarith [pi_pos, ht.2]⟩
  unfold profileModulus
  rw [abs_of_pos (sin_pos_of_mem_Ioo
    ⟨hh.1, hh.2.trans (by linarith [pi_pos] : Real.pi/2 < Real.pi)⟩)]
  have hb := strictMonoOn_sin
    (show Real.pi*t/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [pi_pos, hh.1, hh.2])
    (show Real.pi/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [pi_pos]) hh.2
  simpa using hb

/-- The derivative `HasDerivAt profileModulus (profileModulus₁ t) t`. -/
theorem profileModulus_deriv (t : ℝ) :
    HasDerivAt profileModulus (profileModulus₁ t) t := by
  convert (((hasDerivAt_id t).const_mul Real.pi).div_const 2).sin using 1
  · funext u; simp [profileModulus]
  · simp [profileModulus₁]; ring

/-- The derivative `HasDerivAt profileModulus₁ (profileModulus₂ t) t`. -/
theorem profileModulus₁_deriv (t : ℝ) :
    HasDerivAt profileModulus₁ (profileModulus₂ t) t := by
  convert ((((hasDerivAt_id t).const_mul Real.pi).div_const 2).cos.const_mul (Real.pi/2)) using 1
  · funext u; simp [profileModulus₁]
  · simp [profileModulus₂]; ring

/-- The derivative `HasDerivAt profileWeight (profileWeight₁ t) t`. -/
theorem profileWeight_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt profileWeight (profileWeight₁ t) t := by
  have hp : sin (Real.pi*t) ≠ 0 := (Real.sqrt_pos.mp (profileWeight_pos ht)).ne'
  convert (((hasDerivAt_id t).const_mul Real.pi).sin.sqrt hp) using 1
  · funext u; simp [profileWeight]
  · simp [profileWeight₁, profileWeight]; ring

/-- The derivative `HasDerivAt profileWeight₁ (profileWeight₂ t) t`. -/
theorem profileWeight₁_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt profileWeight₁ (profileWeight₂ t) t := by
  have hw := profileWeight_deriv ht
  have hs := (profileWeight_pos ht).ne'
  have hd := ((((hasDerivAt_id t).const_mul Real.pi).cos.const_mul Real.pi)).div
    (hw.const_mul 2) (mul_ne_zero (by norm_num) hs)
  convert hd using 1
  · funext u; simp [profileWeight₁]
  · simp only [profileWeight₂, profileWeight₁, id_eq]
    generalize profileWeight t = w at hs ⊢
    field_simp [hs]
    ring

/-- The derivative `HasDerivAt profileElliptic (profileElliptic₁ t) t`. -/
theorem profileElliptic_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt profileElliptic (profileElliptic₁ t) t :=
  (ellipticK_deriv (profileModulus_lt_one ht)).comp t (profileModulus_deriv t)

/-- The derivative `HasDerivAt profileElliptic₁ (profileElliptic₂ t)
t`.
-/
theorem profileElliptic₁_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt profileElliptic₁ (profileElliptic₂ t) t := by
  have hd := ((ellipticK₁_deriv (profileModulus_lt_one ht)).comp t
    (profileModulus_deriv t)).mul (profileModulus₁_deriv t)
  convert hd using 1
  · rfl
  · simp only [profileElliptic₂, Function.comp_def]; ring

/-- The derivative `HasDerivAt sineProfile (sineProfile₁ t) t`. -/
theorem sineProfile_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt sineProfile (sineProfile₁ t) t := by
  have hd := ((profileWeight_deriv ht).mul (profileElliptic_deriv ht)).const_mul
    (2/(Real.pi*Real.sqrt Real.pi))
  convert hd using 1
  · funext u; simp only [sineProfile, profileWeight, profileElliptic, profileModulus, Pi.mul_apply]; ring
  · rfl

/-- The derivative `HasDerivAt sineProfile₁ (sineProfile₂ t) t`. -/
theorem sineProfile₁_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt sineProfile₁ (sineProfile₂ t) t := by
  have hd := (((profileWeight₁_deriv ht).mul (profileElliptic_deriv ht)).add
    ((profileWeight_deriv ht).mul (profileElliptic₁_deriv ht))).const_mul
      (2/(Real.pi*Real.sqrt Real.pi))
  convert hd using 1
  · rfl
  · simp only [sineProfile₂]; ring

end
end PersymmetricExtremals.Operators.SineJacobi
