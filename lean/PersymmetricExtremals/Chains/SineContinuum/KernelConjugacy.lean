import PersymmetricExtremals.Chains.SineContinuum.RealLineUnitary
import PersymmetricExtremals.Chains.SineContinuum.GreenOperator
import PersymmetricExtremals.Chains.Continuum.KernelOperator

/-! Conjugacy of the sine kernel with the Green operator, and the complete eigenbasis on the
real line with the reference eigenvalues.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real MeasureTheory
attribute [local instance] Measure.Subtype.measureSpace
set_option backward.isDefEq.respectTransparency false

/-- The kernel operator of the sine density on `L²(ℝ)`.
-/
def sineKernel : Continuum.FeatureSpace →L[ℝ] Continuum.FeatureSpace :=
  Continuum.kernelOperator m_integrable (fun x => (m_positive x).le)

/-- The exponential kernel integral in the sine coordinate is twice the pairing with a row of
the Green kernel:
`(n (X t)/√(SineJacobi.phi t)) * (∫ y, exp (-|X t-y|)*n y*f y)=
2*inner ℝ (greenRow ⟨t,⟨ht.1.le,ht.2.le⟩⟩) (realLineUnitary f)`.
-/
theorem transformed_kernel_integral (f : Continuum.FeatureSpace) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) :
    (n (X t)/√(SineJacobi.phi t)) *
      (∫ y, exp (-|X t-y|)*n y*f y)=
    2*inner ℝ (greenRow ⟨t,⟨ht.1.le,ht.2.le⟩⟩) (realLineUnitary f) := by
  have hp := SineJacobi.phi_pos ht
  have hq : n (X t)/√(SineJacobi.phi t)=√(SineJacobi.phi t) := by
    rw [n_X ht]
    apply (div_eq_iff (sqrt_pos.mpr hp).ne').mpr
    simpa only [pow_two] using (sq_sqrt hp.le).symm
  rw [hq,coordinate_integral]
  rw [← integral_Icc_eq_integral_Ioo]
  rw [← integral_subtype (s := Icc (0:ℝ) 1) measurableSet_Icc
    (fun s : ℝ => (SineJacobi.phi s)⁻¹*(exp (-|X t-X s|)*n (X s)*f (X s)))]
  rw [← integral_const_mul,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [realLineUnitary_ae f,greenRow_ae ⟨t,⟨ht.1.le,ht.2.le⟩⟩,
    interval_interior_ae] with s hu hg hs
  rw [hg]
  change √(SineJacobi.phi t)*((SineJacobi.phi s)⁻¹*
    (exp (-|X t-X s|)*n (X s)*f (X s)))=
    2*((realLineUnitary f s)*green t s)
  rw [hu,n_X hs]
  have he := exponential_kernel ht hs
  have hps := SineJacobi.phi_pos hs
  field_simp [(sqrt_pos.mpr hps).ne',hps.ne']
  calc
    _ = (√(SineJacobi.phi t)*√(SineJacobi.phi s)*exp (-|X t-X s|))*f (X s) := by ring
    _ = _ := by rw [he]; ring

/-- Conjugacy of the sine kernel and twice the Green operator, on all L² vectors:
`realLineUnitary (sineKernel f)= (2:ℝ) • greenOperator (realLineUnitary f)`.
-/
theorem sineKernel_conjugacy_apply (f : Continuum.FeatureSpace) :
    realLineUnitary (sineKernel f)= (2:ℝ) • greenOperator (realLineUnitary f) := by
  apply Lp.ext
  have hk := realLineWeight.base_ac.ae_eq
    (X_interval_measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (Continuum.kernelOperator_coe m_integrable (fun x => (m_positive x).le) f))
  filter_upwards [realLineUnitary_ae (sineKernel f),hk,
    Lp.coeFn_smul (2:ℝ) (greenOperator (realLineUnitary f)),
    greenOperator_ae (realLineUnitary f),interval_interior_ae] with t hu hk hs hg ht
  change sineKernel f (X t)=_ at hk
  rw [hu,hk,hs]
  simp only [Function.comp_def,Pi.smul_apply,smul_eq_mul,sqrt_m]
  rw [hg]
  rw [← transformed_kernel_integral f ht]
  ring

/-- The complete eigenbasis on the real line, transported from `L²(0, 1)`; its eigenvalues are
the reference eigenvalues.
-/
def sineRealHilbertBasis : HilbertBasis ℕ ℝ Continuum.FeatureSpace :=
  HilbertBasis.ofRepr (realLineUnitary.trans sineHilbertBasis.repr)

/-- The identity `sineRealHilbertBasis j=realLineUnitary.symm (sineHilbertBasis j)`. -/
theorem sineRealHilbertBasis_apply (j : ℕ) :
    sineRealHilbertBasis j=realLineUnitary.symm (sineHilbertBasis j) := rfl

/-- The transported sine--Legendre basis diagonalizes the sine kernel with the reference
eigenvalues.
-/
theorem sineKernel_basis (j : ℕ) :
    sineKernel (sineRealHilbertBasis j)=
      Continuum.referenceEigenvalue j • sineRealHilbertBasis j := by
  apply realLineUnitary.injective
  rw [sineKernel_conjugacy_apply,sineRealHilbertBasis_apply,
    realLineUnitary.apply_symm_apply,greenOperator_basis,map_smul,
    realLineUnitary.apply_symm_apply]
  rw [smul_smul,mu_reference]
  congr 1
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
