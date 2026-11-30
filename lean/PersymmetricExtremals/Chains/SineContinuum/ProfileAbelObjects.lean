import PersymmetricExtremals.Chains.SineContinuum.LegendreAbelProduct
import PersymmetricExtremals.Chains.SineContinuum.Article

/-! The profile, Abel primitive and coefficients used in Sections 5 and 6. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set MeasureTheory

/-- The smaller elliptic parameter above a given `sin θ ^ 2`. -/
def profileAbelParameter (v : ℝ) : ℝ := (1-sqrt (1-v))/2

/-- The canonical profile divided by its sine factor after squaring. -/
def profileAbelPhi (v : ℝ) : ℝ :=
  sqrt v * hypergeometricF (profileAbelParameter v)^2 *
    hypergeometricF (1-profileAbelParameter v)^2

theorem profile_sineDensity_reflect (t : ℝ) : sineDensity (1-t) = sineDensity t := by
  unfold sineDensity
  rw [sineParameter_reflect, sub_sub_cancel,
    show π*(1-t)=π-π*t by ring, sin_pi_sub]
  ring

private theorem sineParameter_cosine (t : ℝ) :
    sineParameter t = (1-cos (π*t))/2 := by
  have he : cos (π*t)=1-2*sin (π*t/2)^2 := by
    conv_lhs => rw [show π*t = π*t/2+π*t/2 by ring, cos_add]
    linear_combination sin_sq_add_cos_sq (π*t/2)
  unfold sineParameter
  linarith

theorem profileAbelPhi_on_angular {t : ℝ} (ht : t ∈ Ioo 0 1) :
    profileAbelPhi (sin (π*t)^2) = sineDensity t^2/sin (π*t) := by
  let θ := π*t
  have hθ : θ ∈ Ioo 0 π :=
    ⟨mul_pos pi_pos ht.1, by simpa [θ] using mul_lt_mul_of_pos_left ht.2 pi_pos⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hcos : sqrt (1-sin θ^2) = |cos θ| := by
    rw [show 1-sin θ^2=cos θ^2 by linarith [sin_sq_add_cos_sq θ], sqrt_sq_eq_abs]
  have hpr : profileAbelParameter (sin θ^2) = sineParameter t ∨
      profileAbelParameter (sin θ^2) = 1-sineParameter t := by
    rw [profileAbelParameter, hcos, sineParameter_cosine]
    change (1-|cos θ|)/2 = (1-cos θ)/2 ∨ (1-|cos θ|)/2 = 1-(1-cos θ)/2
    by_cases hc : 0 ≤ cos θ
    · left
      rw [abs_of_nonneg hc]
    · right
      rw [abs_of_neg (lt_of_not_ge hc)]
      ring
  change profileAbelPhi (sin θ^2) = sineDensity t^2/sin θ
  rw [profileAbelPhi, sqrt_sq hs.le]
  unfold sineDensity
  change _ = (sin θ*hypergeometricF (sineParameter t)*hypergeometricF (1-sineParameter t))^2/sin θ
  apply (eq_div_iff hs.ne').2
  rcases hpr with he | he
  · rw [he]
    ring
  · rw [he, sub_sub_cancel]
    ring

def profileAbelPrimitive (v : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..v, profileAbelPhi s / sqrt (v-s)

/-- The derivative within the profile interval specifies the endpoint value. -/
def profileAbelDensity (v : ℝ) : ℝ :=
  sqrt v * derivWithin profileAbelPrimitive (Icc 0 1) v

theorem profileAbelDensity_interior {v : ℝ} (hv : v ∈ Ioo 0 1) :
    profileAbelDensity v = sqrt v * deriv profileAbelPrimitive v := by
  unfold profileAbelDensity
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hv.1 hv.2)]

def profileFrequency (j : ℕ) : ℝ := (j:ℝ)+1/2

def profileXi (j : ℕ) : ℝ :=
  π*profileFrequency j^2*∫ v in (0:ℝ)..1, profileAbelDensity v*legendre j (1-2*v)

def profileXiTilde (j : ℕ) : ℝ := (1-1/(2*profileFrequency j^2))*profileXi j

end

end PersymmetricExtremals.Chains.SineContinuum
