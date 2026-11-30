import PersymmetricExtremals.Chains.SineContinuum.Density
import PersymmetricExtremals.Chains.Continuum.ExponentialFeature

/-! Sine features in the Hilbert space `L²(0,1)`.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real PersymmetricExtremals.Chains.Continuum
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- The identity `exp (2*X t)=l t/r t`. -/
theorem exp_twice_X {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : exp (2*X t)=l t/r t := by
  rw [X_log_ratio ht]
  rw [show (2:ℝ)*(1/2*log (l t/r t))=log (l t/r t) by ring]
  exact exp_log (div_pos (l_positive ht) (r_positive ht))

/-- The identity `sqrt (SineJacobi.phi t)*sqrt (SineJacobi.phi s)*exp (X t-X s)=l t*r s`. -/
theorem ordered_kernel {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1) :
    sqrt (SineJacobi.phi t)*sqrt (SineJacobi.phi s)*exp (X t-X s)=l t*r s := by
  have hsq : (sqrt (SineJacobi.phi t)*sqrt (SineJacobi.phi s)*exp (X t-X s))^2=(l t*r s)^2 := by
    rw [mul_pow,mul_pow,sq_sqrt (SineJacobi.phi_pos ht).le,sq_sqrt (SineJacobi.phi_pos hs).le,
      ← exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show 2*(X t-X s)=2*X t-2*X s by ring,exp_sub,exp_twice_X ht,exp_twice_X hs,
      phi_product,phi_product]
    field_simp [(l_positive hs).ne',(r_positive ht).ne',(r_positive hs).ne']
  have hl : 0 ≤ sqrt (SineJacobi.phi t)*sqrt (SineJacobi.phi s)*exp (X t-X s) := by positivity
  have hr : 0 ≤ l t*r s := mul_nonneg (l_positive ht).le (r_positive hs).le
  nlinarith

/-- The transformed exponential kernel is twice the continuous Green kernel,
including its off-diagonal entries.

The identity `sqrt (SineJacobi.phi t)*sqrt (SineJacobi.phi s)*exp (-|X t-X s|)=2*green t s`.
-/
theorem exponential_kernel {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1) :
    sqrt (SineJacobi.phi t)*sqrt (SineJacobi.phi s)*exp (-|X t-X s|)=2*green t s := by
  rcases le_total t s with h | h
  · have hX := X_strictMono.monotoneOn ht hs h
    rw [abs_of_nonpos (sub_nonpos.mpr hX),neg_neg,ordered_kernel ht hs]
    simp only [green,min_eq_left h,max_eq_right h]
    ring
  · have hX := X_strictMono.monotoneOn hs ht h
    rw [abs_of_nonneg (sub_nonneg.mpr hX)]
    rw [show -(X t-X s)=X s-X t by ring]
    rw [mul_comm (sqrt (SineJacobi.phi t)) (sqrt (SineJacobi.phi s)),ordered_kernel hs ht]
    simp only [green,min_eq_right h,max_eq_left h]
    ring

/-- The sine feature `√(φ t) · feature (X t)` in the feature space `L²(ℝ)`. -/
def sineFeature (t : ℝ) : FeatureSpace := sqrt (SineJacobi.phi t) • feature (X t)

/-- The identity `inner ℝ (sineFeature t) (sineFeature s)=2*green t s`. -/
theorem sineFeature_inner {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1) :
    inner ℝ (sineFeature t) (sineFeature s)=2*green t s := by
  rw [sineFeature,sineFeature,real_inner_smul_left,real_inner_smul_right,feature_inner]
  have h := exponential_kernel ht hs
  nlinarith [h]

end
end PersymmetricExtremals.Chains.SineContinuum
