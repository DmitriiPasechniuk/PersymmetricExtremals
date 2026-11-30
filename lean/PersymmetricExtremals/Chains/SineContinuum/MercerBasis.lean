import PersymmetricExtremals.Chains.SineContinuum.KernelConjugacy
import PersymmetricExtremals.Chains.Sobolev.Hilbert
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Complete feature-space eigenbasis, constructed from the synthesis operator.
Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion. The needed form is
proved here.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true

/-- The evaluation operator of the sine density on `L²(ℝ)`.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
def sineEvaluation : Continuum.FeatureSpace →L[ℝ] Continuum.FeatureSpace :=
  Continuum.evaluationOperator m_integrable (fun x => (m_positive x).le)

/-- The evaluation operator of the sine density is injective.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
theorem sineEvaluation_injective : Function.Injective sineEvaluation := by
  apply (LinearMap.ker_eq_bot).mp
  apply bot_unique
  intro u hu
  change u=0
  have hz : sineEvaluation u=0 := hu
  have ha : Continuum.rawEvaluation m u=ᵐ[volume] (fun _ => 0) := by
    have h := Continuum.evaluationOperator_coe m_integrable (fun x => (m_positive x).le) u
    change sineEvaluation u=ᵐ[volume] Continuum.rawEvaluation m u at h
    rw [hz] at h
    exact h.symm.trans (Lp.coeFn_zero ℝ 2 volume)
  have hc : Continuous (Continuum.rawEvaluation m u) :=
    m_continuous.sqrt.mul (Continuum.feature_continuous.inner continuous_const)
  have he := hc.ae_eq_iff_eq volume continuous_const |>.mp ha
  have hr : Sobolev.H1.rep u=Sobolev.H1.rep 0 := by
    funext x
    have h := congrFun he x
    rw [Continuum.rawEvaluation,sqrt_m] at h
    have hinner : inner ℝ (Continuum.feature x) u=0 :=
      (mul_eq_zero.mp h).resolve_left (n_positive x).ne'
    simp only [Sobolev.H1.rep,Sobolev.causalValue,hinner,inner_zero_right,mul_zero]
  exact Sobolev.H1.rep_injective hr

/-- The Mercer vector: the adjoint evaluation of the `j`-th transported basis vector,
divided by `√λ_j`.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
def mercerVector (j : ℕ) : Continuum.FeatureSpace :=
  (√(Continuum.referenceEigenvalue j))⁻¹ • sineEvaluation.adjoint (sineRealHilbertBasis j)

/-- The identity `sineEvaluation (mercerVector j)=√(Continuum.referenceEigenvalue j) •
sineRealHilbertBasis j`.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
theorem sineEvaluation_mercerVector (j : ℕ) :
    sineEvaluation (mercerVector j)=√(Continuum.referenceEigenvalue j) • sineRealHilbertBasis j := by
  rw [mercerVector,map_smul]
  have he : sineEvaluation (sineEvaluation.adjoint (sineRealHilbertBasis j))=
      Continuum.referenceEigenvalue j • sineRealHilbertBasis j := sineKernel_basis j
  rw [he,smul_smul]
  congr 1
  have hp := Continuum.referenceEigenvalue_pos j
  apply (inv_mul_eq_iff_eq_mul₀ (sqrt_pos.mpr hp).ne').mpr
  simpa only [pow_two] using (sq_sqrt hp.le).symm

/-- The Mercer vectors are orthonormal.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
theorem mercerVector_orthonormal : Orthonormal ℝ mercerVector := by
  rw [orthonormal_iff_ite]
  intro i j
  have h : inner ℝ (sineEvaluation.adjoint (sineRealHilbertBasis i))
      (sineEvaluation.adjoint (sineRealHilbertBasis j))=
      Continuum.referenceEigenvalue j*inner ℝ (sineRealHilbertBasis i) (sineRealHilbertBasis j) := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    rw [ContinuousLinearMap.adjoint_adjoint]
    change inner ℝ (sineRealHilbertBasis i) (sineKernel (sineRealHilbertBasis j))=_
    rw [sineKernel_basis,real_inner_smul_right]
  rw [mercerVector,mercerVector,real_inner_smul_left,real_inner_smul_right,h]
  by_cases hij : i=j
  · subst j
    rw [real_inner_self_eq_norm_sq,sineRealHilbertBasis.orthonormal.norm_eq_one]
    simp only [one_pow,mul_one,ite_true]
    have hp := Continuum.referenceEigenvalue_pos i
    have hsq := sq_sqrt hp.le
    field_simp [(sqrt_pos.mpr hp).ne']
    nlinarith
  · rw [sineRealHilbertBasis.orthonormal.inner_eq_zero hij]
    simp [hij]

/-- The identity `(Submodule.span ℝ (range mercerVector))ᗮ=⊥`.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
theorem mercerVector_orthogonal_eq_bot :
    (Submodule.span ℝ (range mercerVector))ᗮ=⊥ := by
  apply bot_unique
  intro u hu
  change u=0
  have he : sineEvaluation u=0 := by
    apply sineRealHilbertBasis.repr.injective
    ext j
    simp only [map_zero,lp.coeFn_zero,Pi.zero_apply,sineRealHilbertBasis.repr_apply_apply]
    have h := (Submodule.mem_orthogonal _ _).mp hu (mercerVector j)
      (Submodule.subset_span (mem_range_self j))
    rw [mercerVector,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (sqrt_pos.mpr
      (Continuum.referenceEigenvalue_pos j)).ne')
  exact sineEvaluation_injective (he.trans (map_zero _).symm)

/-- Complete feature-space eigenbasis, constructed from the synthesis operator. Its
completeness uses injectivity of Sobolev evaluation.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
def mercerHilbertBasis : HilbertBasis ℕ ℝ Continuum.FeatureSpace :=
  HilbertBasis.mkOfOrthogonalEqBot mercerVector_orthonormal mercerVector_orthogonal_eq_bot

/-- The identity `mercerHilbertBasis j=mercerVector j`.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
theorem mercerHilbertBasis_apply (j : ℕ) : mercerHilbertBasis j=mercerVector j :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) j

end
end PersymmetricExtremals.Chains.SineContinuum
