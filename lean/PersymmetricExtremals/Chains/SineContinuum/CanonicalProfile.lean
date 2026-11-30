import PersymmetricExtremals.Chains.SineContinuum.CanonicalOperator
import PersymmetricExtremals.Chains.SineContinuum.ProfileMass

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Continuum MeasureTheory
open scoped InnerProductSpace Interval
noncomputable section

theorem sineParameter_eq_coordinate (t : ℝ) : sineParameter t = sineCoordinate t := by
  unfold sineParameter sineCoordinate
  have h : cos (π * t) = 1 - 2 * sin (π * t / 2)^2 := by
    rw [← cos_two_mul_eq_one_sub, show 2 * (π*t/2) = π*t by ring]
  rw [h]
  ring

theorem sineParameter_hasDerivAt (t : ℝ) :
    HasDerivAt sineParameter ((π/2) * sin (π*t)) t := by
  have h : sineParameter = sineCoordinate := funext sineParameter_eq_coordinate
  rw [h]
  exact sineCoordinate_derivative t

theorem sin_eq_two_weight {t : ℝ} (ht : t ∈ Ioo 0 1) :
    sin (π * t) = 2 * sqrt (sineParameter t * (1 - sineParameter t)) := by
  have h0 := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le ht.1.le)
    (by nlinarith [mul_le_mul_of_nonneg_left ht.2.le pi_pos.le] : π*t ≤ π)
  have hsq : sineParameter t * (1 - sineParameter t) = (sin (π*t) / 2)^2 := by
    unfold sineParameter
    have h : sin (π*t) = 2 * sin (π*t/2) * cos (π*t/2) := by
      conv_lhs => rw [show π * t = 2 * (π * t / 2) by ring, sin_two_mul]
    rw [h]
    linear_combination -(sin (π*t/2)^2) * sin_sq_add_cos_sq (π*t/2)
  rw [hsq, sqrt_sq (div_nonneg h0 (by norm_num))]
  ring

theorem canonical_mode_formula (j : ℕ) (t : ℝ) :
    upsilon j t = sqrt (π * ((j : ℝ) + 1/2) * sin (π*t)) * legendre j (cos (π*t)) := by
  unfold upsilon Operators.SineJacobi.profileWeight
  rw [sqrt_mul (by positivity : 0 ≤ π * ((j : ℝ) + 1/2))]

theorem canonicalGreen_series {t s : ℝ} (ht : t ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) :
    HasSum (fun j : ℕ => (1/2 : ℝ) * referenceEigenvalue j * upsilon j t * upsilon j s) (green t s) := by
  convert green_mercer_hasSum ht hs using 1
  funext j
  simp only [div_eq_mul_inv, mu_reference]
  ring

theorem canonical_trace :
    TraceClassOperator.trace sineHilbertBasis ⟨_, twice_greenOperator_traceClass⟩ = 1 := by
  change (∑' j, inner ℝ (sineHilbertBasis j) (((2 : ℝ) • greenOperator) (sineHilbertBasis j))) = 1
  simp only [smul_apply, twice_greenOperator_basis,
    real_inner_smul_right, real_inner_self_eq_norm_sq, sineHilbertBasis.orthonormal.1,
    one_pow, mul_one]
  exact canonicalReference_sum.tsum_eq

end
end PersymmetricExtremals.Chains.SineContinuum
