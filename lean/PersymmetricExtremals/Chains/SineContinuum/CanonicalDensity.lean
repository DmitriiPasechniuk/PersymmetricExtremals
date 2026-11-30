import PersymmetricExtremals.Chains.SineContinuum.KernelConjugacy
import PersymmetricExtremals.Chains.SineContinuum.ProfileEnergy
import PersymmetricExtremals.Chains.Continuum.PackingDensity
import PersymmetricExtremals.Chains.Continuum.InfiniteSorting
import PersymmetricExtremals.Chains.Continuum.SpectralOrder
import PersymmetricExtremals.Finite.OddSquares

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum MeasureTheory Real Set
open scoped ENNReal Interval
noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem sineDensity_eq_phi {t : ℝ} (ht : t ∈ Ioo 0 1) : sineDensity t = SineJacobi.phi t :=
  (sineDensity_eq_green ht).trans (green_diagonal t)

theorem m_eq_sineDensity_sq (x : ℝ) : m x = sineDensity (T x)^2 := by
  rw [sineDensity_eq_phi (T_mem x)]
  rfl

theorem m_X_sineDensity {t : ℝ} (ht : t ∈ Ioo 0 1) :
    m (X t) = sineDensity t^2 := by rw [m_eq_sineDensity_sq, T_X ht]

/-- The full-line density of Lemma 3.5, as a bounded integrable density. -/
def canonicalDensity : PackingDensity where
  value := m
  measurable := m_continuous.measurable
  nonneg x := (m_positive x).le
  integrable := m_integrable
  bounded := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn phi_continuousOn).bddAbove
    refine ⟨C^2, fun x => ?_⟩
    have h := hC (mem_image_of_mem _ (Ioo_subset_Icc_self (T_mem x)))
    change n x ≤ C at h
    exact pow_le_pow_left₀ (n_positive x).le h 2

theorem canonicalDensity_support : Function.support canonicalDensity.value = univ := by
  exact eq_univ_iff_forall.mpr (fun x => (m_positive x).ne')

theorem canonicalDensity_measure_eq (g : ℝ → ℝ) :
    (∫ x, g x ∂canonicalDensity.measure) =
      ∫ t in Ioo (0 : ℝ) 1, g (X t) * sineDensity t := by
  rw [PackingDensity.measure, integral_withDensity_eq_integral_toReal_smul
    canonicalDensity.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (canonicalDensity.nonneg _), smul_eq_mul]
  rw [coordinate_integral]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change (SineJacobi.phi t)⁻¹ * (m (X t) * g (X t)) = g (X t) * sineDensity t
  rw [m_X ht, sineDensity_eq_phi ht]
  field_simp [(SineJacobi.phi_pos ht).ne']

theorem canonicalDensity_energy :
    canonicalDensity.energy = ENNReal.ofReal cSin ∧
      (∫ x, canonicalDensity.value x ^ (3/2 : ℝ)) = cSin := by
  suffices h : (∫ x, canonicalDensity.value x ^ (3/2 : ℝ)) = cSin by
    exact ⟨canonicalDensity.energy_eq_real.trans (congrArg ENNReal.ofReal h), h⟩
  have he (x : ℝ) : canonicalDensity.value x ^ (3/2 : ℝ) = m x * n x := by
    change m x ^ (3/2 : ℝ) = _
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, rpow_add (m_positive x),
      rpow_one, ← sqrt_eq_rpow, sqrt_m]
  simp_rw [he]
  rw [coordinate_integral, ← sineDensity_square_integral,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change (SineJacobi.phi t)⁻¹ * (m (X t) * n (X t)) = sineDensity t^2
  rw [n_X ht, m_X ht, sineDensity_eq_phi ht]
  field_simp [(SineJacobi.phi_pos ht).ne']

/-- The measure used for the weighted real-line target of the canonical unitary. -/
def canonicalWeight : L2Weight (volume : Measure ℝ) where
  w := n
  measurable := n_continuous.measurable
  nonzero := Filter.Eventually.of_forall (fun x => (n_positive x).ne')

private theorem canonicalWeight_kernel (f : canonicalDensity.space) :
    canonicalWeight.equiv (canonicalDensity.kernel f) = sineKernel (canonicalWeight.equiv f) := by
  apply Lp.ext
  have hk := canonicalWeight.base_ac.ae_eq (canonicalDensity.kernel_ae f)
  filter_upwards [canonicalWeight.mul_ae (canonicalDensity.kernel f), hk,
    kernelOperator_coe m_integrable (fun y => (m_positive y).le) (canonicalWeight.equiv f)] with x hw hk hs
  change canonicalWeight.mul (canonicalDensity.kernel f) x =
    kernelOperator m_integrable (fun y => (m_positive y).le) (canonicalWeight.equiv f) x
  refine hw.trans ((congrArg (n x * ·) hk).trans ?_)
  simp only [sqrt_m] at hs
  refine (congrArg (n x * ·) ?_).trans hs.symm
  change (∫ y, exp (-|x-y|) * f y ∂volume.withDensity
    (fun y => ENNReal.ofReal (canonicalDensity.value y))) =
    ∫ y, exp (-|x-y|) * n y * canonicalWeight.mul f y
  rw [integral_withDensity_eq_integral_toReal_smul
    canonicalDensity.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [canonicalWeight.mul_ae f] with y hy
  rw [hy, smul_eq_mul, ENNReal.toReal_ofReal (canonicalDensity.nonneg y)]
  change n y ^ 2 * (exp (-|x-y|) * f y) = exp (-|x-y|) * n y * (n y * f y)
  ring

/-- The weighted unitary of Lemma 3.5, directed from the canonical interval to the line. -/
def canonicalUnitary : LegendreSpace ≃ₗᵢ[ℝ] canonicalDensity.space :=
  realLineUnitary.symm.trans canonicalWeight.equiv.symm

private theorem canonicalUnitary_mul (f : LegendreSpace) :
    canonicalWeight.equiv (canonicalUnitary f) = realLineUnitary.symm f :=
  canonicalWeight.equiv.apply_symm_apply _

theorem canonicalUnitary_ae (f : LegendreSpace) :
    canonicalUnitary f =ᵐ[canonicalDensity.measure]
      fun x => f (T_interval x) / sqrt (sineDensity (T x)) := by
  have h := canonicalWeight.mul_ae (canonicalUnitary f)
  change canonicalWeight.equiv (canonicalUnitary f) =ᵐ[volume]
    (fun x => n x * canonicalUnitary f x) at h
  rw [canonicalUnitary_mul] at h
  have h' := h.symm.trans (realLineUnitary_symm_ae f)
  filter_upwards [canonicalWeight.weight_ac.ae_eq h'] with x hx
  change n x * canonicalUnitary f x = sqrt (n x) * f (T_interval x) at hx
  rw [sineDensity_eq_phi (T_mem x)]
  change canonicalUnitary f x = f (T_interval x) / sqrt (n x)
  have hn := n_positive x
  have hS := (sqrt_pos.mpr hn).ne'
  apply (eq_div_iff hS).mpr
  calc
    canonicalUnitary f x * sqrt (n x) = (n x * canonicalUnitary f x) / sqrt (n x) := by
      apply (eq_div_iff hS).mpr
      rw [mul_assoc, ← pow_two, sq_sqrt hn.le, mul_comm]
    _ = f (T_interval x) := by rw [hx, mul_div_cancel_left₀ _ hS]

theorem canonicalUnitary_kernel (f : LegendreSpace) :
    canonicalDensity.kernel (canonicalUnitary f) = canonicalUnitary ((2 : ℝ) • greenOperator f) := by
  apply canonicalWeight.equiv.injective
  have h := canonicalWeight_kernel (canonicalUnitary f)
  rw [h, canonicalUnitary_mul, canonicalUnitary_mul]
  apply realLineUnitary.injective
  rw [sineKernel_conjugacy_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem canonicalReference_sum : HasSum referenceEigenvalue 1 := by
  convert odd_reciprocal_squares.mul_left (8 / π^2) using 1
  · funext k
    unfold referenceEigenvalue
    field_simp [pi_ne_zero]
  · field_simp [pi_ne_zero]

private theorem reference_strictAnti : StrictAnti referenceEigenvalue := by
  intro i j hij
  rw [referenceEigenvalue_eq,referenceEigenvalue_eq]
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  have hc : (i:ℝ) < j := Nat.cast_lt.mpr hij
  have hsq : ((i:ℝ)+1/2)^2 < ((j:ℝ)+1/2)^2 := by nlinarith
  exact mul_lt_mul_of_pos_left hsq (sq_pos_of_pos pi_pos)

/-- The complete spectral data for the weighted kernel in volume coordinates. -/
def canonicalSpectralData : PositiveSpectralData sineKernel where
  Index := ℕ
  basis := sineRealHilbertBasis
  eig := referenceEigenvalue
  equation := sineKernel_basis
  nonneg j := (referenceEigenvalue_pos j).le
  summable := canonicalReference_sum.summable

theorem canonicalDensity_eigenvalue (j : ℕ) :
    canonicalDensity.eigenvalue j = referenceEigenvalue j := by
  have hd := density_kernel_eigenvalue_eq canonicalDensity.integrable canonicalDensity.nonneg
    canonicalDensity.featureSpectralData
  have he := eigenvalue_basis_independent
    (kernelSpectralData m_integrable (fun x => (m_positive x).le)) canonicalSpectralData
  change canonicalDensity.eigenvalue = _ at hd
  change kernelEigenvalue canonicalDensity.integrable canonicalDensity.nonneg =
    canonicalSpectralData.eigenvalue at he
  rw [hd, he]
  exact spectralSorted_nat reference_strictAnti referenceEigenvalue_pos _ _

end
end PersymmetricExtremals.Chains.SineContinuum
