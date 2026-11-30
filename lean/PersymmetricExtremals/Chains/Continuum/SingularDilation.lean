import PersymmetricExtremals.Chains.Continuum.GramCompact
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

namespace PersymmetricExtremals.Chains.Continuum

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

abbrev DilationSpace (E F : Type*) := WithLp 2 (E × F)

/-- The real self-adjoint block with off-diagonal entries `A*` and `A`. -/
def singularDilation (A : E →L[ℝ] F) : DilationSpace E F →L[ℝ] DilationSpace E F :=
  let U := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  let f := (.inl ℝ E F) ∘L (A.adjoint ∘L .snd ℝ E F)
  let g := (.inr ℝ E F) ∘L (A ∘L .fst ℝ E F)
  U.symm.toContinuousLinearMap ∘L ((f+g) ∘L U.toContinuousLinearMap)

theorem singularDilation_apply (A : E →L[ℝ] F) (x : DilationSpace E F) :
    singularDilation A x=WithLp.toLp 2 (A.adjoint (WithLp.ofLp x).2,A (WithLp.ofLp x).1) := by
  apply WithLp.ofLp_injective 2
  change (A.adjoint (WithLp.ofLp x).2, (0:F))+((0:E),A (WithLp.ofLp x).1)=_
  simp

theorem singularDilation_isSymmetric (A : E →L[ℝ] F) : (singularDilation A).IsSymmetric := by
  intro x y
  change ⟪singularDilation A x,y⟫_ℝ=⟪x,singularDilation A y⟫_ℝ
  rw [singularDilation_apply,singularDilation_apply]
  simp only [WithLp.prod_inner_apply,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  rw [add_comm]

theorem singularDilation_isCompact (A : E →L[ℝ] F) (hA : IsCompactOperator A) :
    IsCompactOperator (singularDilation A) := by
  have hB : IsCompactOperator A.adjoint := by
    apply isCompact_of_adjoint_comp
    rw [ContinuousLinearMap.adjoint_adjoint]
    exact hA.comp_clm _
  let U := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  let f := (.inl ℝ E F) ∘L (A.adjoint ∘L .snd ℝ E F)
  let g := (.inr ℝ E F) ∘L (A ∘L .fst ℝ E F)
  have hf : IsCompactOperator f := (hB.comp_clm (.snd ℝ E F)).clm_comp (.inl ℝ E F)
  have hg : IsCompactOperator g := (hA.comp_clm (.fst ℝ E F)).clm_comp (.inr ℝ E F)
  exact ((hf.add hg).comp_clm U.toContinuousLinearMap).clm_comp U.symm.toContinuousLinearMap

/-- A nonzero spectral relation of the block gives the squared Gram level. -/
theorem singularDilation_eigen_to_gram (A : E →L[ℝ] F) {t : ℝ} (ht : t≠0)
    {z : DilationSpace E F} (hz : z≠0) (he : singularDilation A z=t • z) :
    let x := (WithLp.ofLp z).1
    x≠0 ∧ (A.adjoint ∘L A) x=t^2 • x := by
  let x := (WithLp.ofLp z).1
  let y := (WithLp.ofLp z).2
  have h₁ : A.adjoint y=t • x := by
    have h := congrArg (fun v : DilationSpace E F => (WithLp.ofLp v).1) he
    rw [singularDilation_apply] at h
    exact h
  have h₂ : A x=t • y := by
    have h := congrArg (fun v : DilationSpace E F => (WithLp.ofLp v).2) he
    rw [singularDilation_apply] at h
    exact h
  refine ⟨?_,?_⟩
  · intro hx
    change x=0 at hx
    have hTy : t • y=0 := by rw [← h₂,hx,map_zero]
    have hy := (smul_eq_zero.mp hTy).resolve_left ht
    have hZero : WithLp.ofLp z= (0 : E × F) := Prod.ext hx hy
    exact hz (WithLp.ofLp_injective 2 hZero)
  · change A.adjoint (A x)=t^2 • x
    rw [h₂,map_smul,h₁,smul_smul,pow_two]

/-- Both signs of a positive Gram level give block eigenvectors. -/
theorem singularDilation_gram_to_eigen (A : E →L[ℝ] F) {t : ℝ} (ht : t≠0)
    {x : E} (hx : x≠0) (he : (A.adjoint ∘L A) x=t^2 • x) :
    ∃ z : DilationSpace E F, z≠0 ∧ singularDilation A z=t • z := by
  let y := t⁻¹ • A x
  let z := WithLp.toLp 2 (x,y)
  refine ⟨z,?_,?_⟩
  · intro hz
    exact hx (congrArg (fun v : DilationSpace E F => (WithLp.ofLp v).1) hz)
  · have h₁ : A.adjoint y=t • x := by
      unfold y
      change A.adjoint (A x)=t^2 • x at he
      rw [map_smul,he,smul_smul,pow_two,← mul_assoc,inv_mul_cancel₀ ht,one_mul]
    have h₂ : A x=t • y := by
      unfold y
      rw [smul_smul,mul_inv_cancel₀ ht,one_smul]
    rw [singularDilation_apply]
    change WithLp.toLp 2 (A.adjoint y,A x)=WithLp.toLp 2 (t • x,t • y)
    rw [h₁,h₂]

end
end PersymmetricExtremals.Chains.Continuum
