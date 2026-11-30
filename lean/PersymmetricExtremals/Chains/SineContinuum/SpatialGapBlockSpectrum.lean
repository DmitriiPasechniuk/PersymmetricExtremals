import PersymmetricExtremals.Chains.Continuum.SingularDilation
import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeCovarianceBasis
import PersymmetricExtremals.Chains.StringMeasure.BridgeRootSamplingCovariance
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum StringMeasure MeasureTheory Module Module.End Real Set
open scoped InnerProductSpace

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

def spatialCommonMeasure : Measure UnitPoint := θ+canonicalBridgeMeasure

instance spatialCommonMeasure_finite : IsFiniteMeasure (spatialCommonMeasure θ) := by
  unfold spatialCommonMeasure
  infer_instance

def spatialRootMap : bridgeSpace →L[ℝ] BridgeL2 (spatialCommonMeasure θ) :=
  bridgeRootSampling θ (spatialCommonMeasure θ) (Measure.le_add_right le_rfl)

def spatialReferenceRootMap : bridgeSpace →L[ℝ] BridgeL2 (spatialCommonMeasure θ) :=
  bridgeRootSampling canonicalBridgeMeasure (spatialCommonMeasure θ) (Measure.le_add_left le_rfl)

abbrev SpatialBlockSpace (θ : Measure UnitPoint) := DilationSpace bridgeSpace (BridgeL2 (spatialCommonMeasure θ))

def spatialGapBlock : SpatialBlockSpace θ →L[ℝ] SpatialBlockSpace θ :=
  singularDilation (spatialRootMap θ)

theorem spatialRootMap_covariance : (spatialRootMap θ).adjoint ∘L spatialRootMap θ=bridgeCovariance θ :=
  bridgeRootSampling_covariance θ _ _

theorem spatialReferenceRootMap_covariance :
    (spatialReferenceRootMap θ).adjoint ∘L spatialReferenceRootMap θ=bridgeCovariance canonicalBridgeMeasure :=
  bridgeRootSampling_covariance canonicalBridgeMeasure _ _

theorem spatialGapBlock_compact : IsCompactOperator (spatialGapBlock θ) :=
  singularDilation_isCompact _ (bridgeRootSampling_isCompact θ _ _)

theorem spatialGapBlock_selfAdjoint : IsSelfAdjoint (spatialGapBlock θ) :=
  (singularDilation_isSymmetric (spatialRootMap θ)).isSelfAdjoint

private theorem sorted_has_positive_index {ι : Type*} {a : ι → ℝ}
    (hs : Summable a) (ha : ∀ i, 0≤a i) {i : ι} (hp : 0<a i) :
    ∃ n, spectralSorted hs n=a i := by
  classical
  obtain ⟨n,hi⟩ := spectralSelected_exhausts hs ha hp
  induction n with
  | zero => simp [spectralSelected] at hi
  | succ n ih =>
    rw [spectralSelected] at hi
    cases h : spectralNext hs (spectralSelected hs n) with
    | none =>
      simp only [h] at hi
      exact ih hi
    | some j =>
      simp only [h] at hi
      rcases Finset.mem_insert.mp hi with rfl | hm
      · exact ⟨n,spectralSorted_eq hs h⟩
      · exact ih hm

private theorem sorted_level_is_eigenvalue (n : ℕ)
    (hp : 0<(bridgeCovarianceData θ).eigenvalue n) :
    ∃ x : bridgeSpace, x≠0 ∧ bridgeCovariance θ x=(bridgeCovarianceData θ).eigenvalue n • x := by
  let D := bridgeCovarianceData θ
  change 0<spectralSorted D.summable n at hp
  cases h : spectralNext D.summable (spectralSelected D.summable n) with
  | none => simp [spectralSorted,h] at hp
  | some i =>
    have hi : D.eigenvalue n=D.eig i := spectralSorted_eq D.summable h
    exact ⟨D.basis i,D.basis.orthonormal.ne_zero i,hi.symm ▸ D.equation i⟩

private theorem spatialGapBlock_zero_mem : (0:ℝ) ∈ spectrum ℝ (spatialGapBlock θ) := by
  rw [spectrum.zero_mem_iff]
  rintro ⟨u,hu⟩
  let E := SpatialBlockSpace θ
  have hOne : (↑u⁻¹ : E →L[ℝ] E) ∘L spatialGapBlock θ=1 := by
    rw [← hu]
    exact u.inv_mul
  have hI : IsCompactOperator ((↑u⁻¹ : E →L[ℝ] E) ∘L spatialGapBlock θ) :=
    (spatialGapBlock_compact θ).clm_comp _
  have hfd : FiniteDimensional ℝ E := by
    rw [hOne] at hI
    exact (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).1 hI
  let _ : FiniteDimensional ℝ E := hfd
  let U := WithLp.prodContinuousLinearEquiv 2 ℝ bridgeSpace (BridgeL2 (spatialCommonMeasure θ))
  let j : bridgeSpace →ₗ[ℝ] E := U.symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.inl ℝ bridgeSpace (BridgeL2 (spatialCommonMeasure θ)))
  have hj : Function.Injective j := U.symm.injective.comp LinearMap.inl_injective
  let _ : FiniteDimensional ℝ bridgeSpace := FiniteDimensional.of_injective j hj
  let _ : Finite ℕ := canonicalBridgeCovarianceMode_orthonormal.linearIndependent.finite_of_isNoetherian
  exact _root_.not_finite ℕ

/-- The exact spectrum of the common-measure block operator. -/
theorem spatialGapBlock_spectrum (t : ℝ) : t∈spectrum ℝ (spatialGapBlock θ) ↔
    t=0 ∨ ∃ j : ℕ, t=sqrt ((bridgeCovarianceData θ).eigenvalue j) ∨
      t= -sqrt ((bridgeCovarianceData θ).eigenvalue j) := by
  by_cases ht : t=0
  · subst t
    exact ⟨fun _ => Or.inl rfl,fun _ => spatialGapBlock_zero_mem θ⟩
  rw [← (spatialGapBlock_compact θ).hasEigenvalue_iff_mem_spectrum ht]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h.exists_hasEigenvector
    obtain ⟨hEq,hZ⟩ := (hasEigenvector_iff.1 hz)
    have he : spatialGapBlock θ z=t • z := mem_eigenspace_iff.1 hEq
    have hg := singularDilation_eigen_to_gram (spatialRootMap θ) ht hZ he
    let x := (WithLp.ofLp z).1
    have hG : bridgeCovariance θ x=t^2 • x := by
      rw [← spatialRootMap_covariance θ]
      exact hg.2
    let D := bridgeCovarianceData θ
    obtain ⟨i,hi⟩ := D.index_of_eigenvector (bridgeCovariance_positive θ).isSymmetric hg.1 hG
    have hp : 0<D.eig i := hi.symm ▸ sq_pos_of_ne_zero ht
    obtain ⟨n,hn⟩ := sorted_has_positive_index D.summable D.nonneg hp
    have hb : D.eigenvalue n=t^2 := hn.trans hi
    refine Or.inr ⟨n,?_⟩
    change t=sqrt (D.eigenvalue n) ∨ t= -sqrt (D.eigenvalue n)
    rw [hb,sqrt_sq_eq_abs]
    rcases le_total 0 t with hT | hT
    · exact Or.inl (abs_of_nonneg hT).symm
    · exact Or.inr (by rw [abs_of_nonpos hT,neg_neg])
  · rintro (h | ⟨n,he | he⟩)
    · exact (ht h).elim
    all_goals
      let D := bridgeCovarianceData θ
      have hSq : t^2=D.eigenvalue n := by
        rw [he]
        have h := sq_sqrt ((bridgeCovarianceData θ).eigenvalue_nonneg n)
        first | exact h | simpa only [neg_sq] using h
      obtain ⟨x,hx,h₀⟩ := sorted_level_is_eigenvalue θ n (hSq ▸ sq_pos_of_ne_zero ht)
      have hGram : ((spatialRootMap θ).adjoint ∘L spatialRootMap θ) x=t^2 • x := by
        rw [spatialRootMap_covariance θ,hSq]
        exact h₀
      obtain ⟨z,hz,hZ⟩ := singularDilation_gram_to_eigen (spatialRootMap θ) ht hx hGram
      exact hasEigenvalue_of_hasEigenvector ((hasEigenvector_iff).2 ⟨mem_eigenspace_iff.2 hZ,hz⟩)

end
end PersymmetricExtremals.Chains.SineContinuum
