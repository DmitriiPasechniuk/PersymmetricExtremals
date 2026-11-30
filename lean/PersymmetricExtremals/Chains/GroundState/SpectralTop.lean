import PersymmetricExtremals.Chains.Continuum.SpectralQuadratic
import Mathlib.Analysis.InnerProductSpace.Rayleigh

namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace PositiveSpectralData
variable {T : E →L[ℝ] E} (D : PositiveSpectralData T)

omit [CompleteSpace E] in
theorem top_quadratic_bound (x : E) : inner ℝ x (T x) ≤ D.eigenvalue 0*‖x‖^2 :=
  D.quadratic_le_eigenvalue 0 x (by simp [spectralSelected])

omit [CompleteSpace E] in
theorem top_attained (htrace : 0 < ∑' i, D.eig i) :
    0 < D.eigenvalue 0 ∧ ∃ x : E, ‖x‖=1 ∧ T x=D.eigenvalue 0 • x := by
  have hp : ∃ i, 0 < D.eig i := by
    by_contra! hn
    have he : D.eig=0 := funext (fun i => le_antisymm (hn i) (D.nonneg i))
    simp [he] at htrace
  cases he : spectralNext D.summable (spectralSelected D.summable 0) with
  | none =>
    obtain ⟨i,hi⟩ := hp
    have hn := spectralNext_none D.summable he i (by simp [spectralSelected])
    exact (not_lt_of_ge hn hi).elim
  | some i =>
    have hi := spectralNext_some D.summable he
    have hlambda : D.eigenvalue 0=D.eig i := spectralSorted_eq D.summable he
    refine ⟨hlambda ▸ hi.2.1, D.basis i, D.basis.orthonormal.norm_eq_one i, ?_⟩
    rw [hlambda, D.equation]

end PositiveSpectralData
end
end PersymmetricExtremals.Chains.Continuum
