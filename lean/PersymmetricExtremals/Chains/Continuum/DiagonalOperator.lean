import PersymmetricExtremals.Chains.Continuum.NuclearSeries
import PersymmetricExtremals.Chains.Continuum.SpectralQuadratic

/-! The absolutely summable bounded diagonal operator used in the trace-class spectral perturbation
argument.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open Real
open scoped InnerProductSpace BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The absolutely summable bounded diagonal operator used in the trace-class spectral perturbation
argument.
-/
def diagonalOperator {ι : Type*} (b : HilbertBasis ι ℝ E) (eig : ι → ℝ) : E →L[ℝ] E :=
  ∑' i, eig i • InnerProductSpace.rankOne ℝ (b i) (b i)

/-- Summability: `Summable (fun i => eig i • InnerProductSpace.rankOne ℝ
(b i) (b i))`.
-/
theorem diagonalOperator_summable {ι : Type*} (b : HilbertBasis ι ℝ E) {eig : ι → ℝ}
    (hs : Summable (fun i => |eig i|)) :
    Summable (fun i => eig i • InnerProductSpace.rankOne ℝ (b i) (b i)) := by
  apply Summable.of_norm
  simpa only [norm_smul,InnerProductSpace.norm_rankOne,b.orthonormal.norm_eq_one,
    mul_one,Real.norm_eq_abs] using hs

/-- The identity `diagonalOperator b eig (b j)=eig j • b j`. -/
theorem diagonalOperator_basis {ι : Type*} (b : HilbertBasis ι ℝ E) {eig : ι → ℝ}
    (hs : Summable (fun i => |eig i|)) (j : ι) : diagonalOperator b eig (b j)=eig j • b j := by
  have h := (ContinuousLinearMap.apply ℝ E (b j)).hasSum (diagonalOperator_summable b hs).hasSum
  apply h.unique
  classical
  have he : (fun i => (eig i • InnerProductSpace.rankOne ℝ (b i) (b i)) (b j))=
      Pi.single j (eig j • b j) := by
    funext i
    by_cases hi : i=j
    · subst i
      simp [InnerProductSpace.rankOne_apply,b.orthonormal.norm_eq_one]
    · simp [InnerProductSpace.rankOne_apply,b.orthonormal.inner_eq_zero hi,hi]
  change HasSum (fun i => (eig i • InnerProductSpace.rankOne ℝ (b i) (b i)) (b j)) (eig j • b j)
  rw [he]
  exact hasSum_pi_single j (eig j • b j)

/-- The trace of a diagonal operator is bounded by the sum of the absolute values of its eigenvalues. -/
theorem diagonalOperator_traceBound {ι : Type*} (b : HilbertBasis ι ℝ E) {eig : ι → ℝ}
    (hs : Summable (fun i => |eig i|)) : TraceBound (diagonalOperator b eig) (∑' i, |eig i|) :=
  eigenbasis_traceBound b _ (diagonalOperator_basis b hs) hs

/-- Compactness: `IsCompactOperator (diagonalOperator b eig)`. -/
theorem diagonalOperator_isCompact {ι : Type*} (b : HilbertBasis ι ℝ E) {eig : ι → ℝ}
    (hs : Summable (fun i => |eig i|)) : IsCompactOperator (diagonalOperator b eig) := by
  apply isClosed_setOfPred_isCompactOperator.mem_of_tendsto
    (diagonalOperator_summable b hs).hasSum
  apply Filter.Eventually.of_forall
  intro s
  exact (compactOperator (RingHom.id ℝ) E E).sum_mem
    (fun i _ => (rankOne_isCompact (b i) (b i)).smul (eig i))

/-- A diagonal operator with nonnegative eigenvalues is positive. -/
theorem diagonalOperator_positive {ι : Type*} (b : HilbertBasis ι ℝ E) {eig : ι → ℝ}
    (hs : Summable (fun i => |eig i|)) (hp : ∀ i, 0 ≤ eig i) :
    (diagonalOperator b eig).IsPositive := by
  have hsym : (diagonalOperator b eig).IsSymmetric := by
    intro u v
    have h := diagonalOperator_summable b hs
    have hu := (ContinuousLinearMap.apply ℝ E u).hasSum h.hasSum
    have hv := (ContinuousLinearMap.apply ℝ E v).hasSum h.hasSum
    have h₁ := hu.mapL (innerSL ℝ v)
    have h₂ := hv.mapL (innerSL ℝ u)
    have he : (fun i => inner ℝ v ((eig i • InnerProductSpace.rankOne ℝ (b i) (b i)) u))=
        (fun i => inner ℝ u ((eig i • InnerProductSpace.rankOne ℝ (b i) (b i)) v)) := by
      funext i
      simp only [InnerProductSpace.rankOne_apply,smul_apply,
        real_inner_smul_right]
      rw [real_inner_comm (b i) v,real_inner_comm (b i) u]
      ring
    change HasSum (fun i => inner ℝ v ((eig i • InnerProductSpace.rankOne ℝ (b i) (b i)) u))
      (inner ℝ v (diagonalOperator b eig u)) at h₁
    change HasSum (fun i => inner ℝ u ((eig i • InnerProductSpace.rankOne ℝ (b i) (b i)) v))
      (inner ℝ u (diagonalOperator b eig v)) at h₂
    rw [he] at h₁
    rw [real_inner_comm (diagonalOperator b eig u) v] at h₁
    exact h₁.unique h₂
  refine ⟨hsym,?_⟩
  intro u
  change 0 ≤ inner ℝ (diagonalOperator b eig u) u
  rw [real_inner_comm u (diagonalOperator b eig u),← (eigenbasis_quadratic_hasSum b _ (diagonalOperator_basis b hs) u).tsum_eq]
  exact tsum_nonneg (fun i => mul_nonneg (hp i) (sq_nonneg _))

end
end PersymmetricExtremals.Chains.Continuum
