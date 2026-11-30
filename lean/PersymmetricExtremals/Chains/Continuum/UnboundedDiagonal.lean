import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Equality with mathlib's unbounded adjoint.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A diagonal graph in a Hilbert space, with a prescribed complete Hilbert basis and
arbitrary real eigenvalues.
-/
def UnboundedDiagonalGraph (b : HilbertBasis ℕ ℝ E) (w : ℕ → ℝ) (u v : E) : Prop :=
  ∀ n, b.repr v n=w n*b.repr u n

namespace UnboundedDiagonalGraph
variable {b : HilbertBasis ℕ ℝ E} {w : ℕ → ℝ} {u v v' : E}
/-- The identity `v=v'`. -/
theorem unique (h : UnboundedDiagonalGraph b w u v) (h' : UnboundedDiagonalGraph b w u v') : v=v' := by
  apply b.repr.injective
  ext n
  exact (h n).trans (h' n).symm
end UnboundedDiagonalGraph

/-- The domain of the unbounded diagonal operator: vectors `u` for which the sequence
`w n * b.repr u n` is the coordinate sequence of a vector.
-/
def unboundedDiagonalDomain (b : HilbertBasis ℕ ℝ E) (w : ℕ → ℝ) : Submodule ℝ E where
  carrier := {u | ∃ v, UnboundedDiagonalGraph b w u v}
  zero_mem' := ⟨0,by intro n; simp⟩
  add_mem' := by
    rintro u v ⟨u',hu⟩ ⟨v',hv⟩
    refine ⟨u'+v',?_⟩
    intro n
    simp only [map_add,lp.coeFn_add, Pi.add_apply]
    rw [hu n,hv n,mul_add]
  smul_mem' := by
    rintro c u ⟨v,hv⟩
    refine ⟨c • v,?_⟩
    intro n
    simp only [map_smul,lp.coeFn_smul, Pi.smul_apply,smul_eq_mul]
    rw [hv n]
    ring

/-- The value of the unbounded diagonal operator on a vector of its domain. -/
def unboundedDiagonalValue (b : HilbertBasis ℕ ℝ E) (w : ℕ → ℝ) (u : unboundedDiagonalDomain b w) : E :=
  Classical.choose u.property

/-- The chosen value lies on the diagonal graph. -/
theorem unboundedDiagonalValue_graph (b : HilbertBasis ℕ ℝ E) (w : ℕ → ℝ) (u : unboundedDiagonalDomain b w) :
    UnboundedDiagonalGraph b w u (unboundedDiagonalValue b w u) := Classical.choose_spec u.property

/-- The unbounded diagonal operator, as a partially defined linear map. -/
def unboundedDiagonalOperator (b : HilbertBasis ℕ ℝ E) (w : ℕ → ℝ) : E →ₗ.[ℝ] E where
  domain := unboundedDiagonalDomain b w
  toFun := {
    toFun := unboundedDiagonalValue b w
    map_add' := by
      intro u v
      apply UnboundedDiagonalGraph.unique (unboundedDiagonalValue_graph b w (u+v))
      intro n
      change b.repr (unboundedDiagonalValue b w u+unboundedDiagonalValue b w v) n = w n*b.repr ((u:E)+(v:E)) n
      simp only [map_add,lp.coeFn_add, Pi.add_apply]
      rw [unboundedDiagonalValue_graph b w u n,unboundedDiagonalValue_graph b w v n,mul_add]
    map_smul' := by
      intro c u
      apply UnboundedDiagonalGraph.unique (unboundedDiagonalValue_graph b w (c • u))
      intro n
      change b.repr (c • unboundedDiagonalValue b w u) n = w n*b.repr (c • (u:E)) n
      simp only [map_smul,lp.coeFn_smul, Pi.smul_apply,smul_eq_mul]
      rw [unboundedDiagonalValue_graph b w u n]
      ring }

/-- The unbounded diagonal operator acts diagonally on its domain. -/
theorem unboundedDiagonalOperator_graph (b : HilbertBasis ℕ ℝ E) (w : ℕ → ℝ)
    (u : (unboundedDiagonalOperator b w).domain) :
    UnboundedDiagonalGraph b w u (unboundedDiagonalOperator b w u) := unboundedDiagonalValue_graph b w u

/-- Membership: `b j ∈ unboundedDiagonalDomain b w`. -/
theorem unboundedDiagonalDomain_basis (b : HilbertBasis ℕ ℝ E) (w : ℕ → ℝ) (j : ℕ) :
    b j ∈ unboundedDiagonalDomain b w := by
  refine ⟨w j • b j,?_⟩
  intro n
  classical
  simp only [map_smul,lp.coeFn_smul, Pi.smul_apply,smul_eq_mul,b.repr_self,lp.single_apply]
  by_cases hn : n=j
  · subst n; simp
  · simp [hn]

/-- The identity `unboundedDiagonalOperator b w ⟨b j,unboundedDiagonalDomain_basis b w j⟩=w j • b
j`.
-/
theorem unboundedDiagonalOperator_basis (b : HilbertBasis ℕ ℝ E) (w : ℕ → ℝ) (j : ℕ) :
    unboundedDiagonalOperator b w ⟨b j,unboundedDiagonalDomain_basis b w j⟩=w j • b j := by
  apply UnboundedDiagonalGraph.unique (unboundedDiagonalOperator_graph b w _)
  intro n
  classical
  simp only [map_smul,lp.coeFn_smul, Pi.smul_apply,smul_eq_mul,b.repr_self,lp.single_apply]
  by_cases hn : n=j
  · subst n; simp
  · simp [hn]

/-- The domain of the unbounded diagonal operator is dense. -/
theorem unboundedDiagonalDomain_dense (b : HilbertBasis ℕ ℝ E) (w : ℕ → ℝ) :
    Dense (unboundedDiagonalDomain b w : Set E) := by
  have hs : Submodule.span ℝ (range b) ≤ unboundedDiagonalDomain b w :=
    Submodule.span_le.mpr (by rintro _ ⟨n,rfl⟩; exact unboundedDiagonalDomain_basis b w n)
  have ht := Submodule.topologicalClosure_mono hs
  rw [b.dense_span] at ht
  have he : (unboundedDiagonalDomain b w).topologicalClosure=⊤ := top_unique ht
  rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,he]
  rfl

/-- The unbounded diagonal operator is symmetric.
-/
theorem unboundedDiagonalOperator_symmetric (b : HilbertBasis ℕ ℝ E) (w : ℕ → ℝ) :
    (unboundedDiagonalOperator b w).IsFormalAdjoint (unboundedDiagonalOperator b w) := by
  intro u v
  rw [← b.tsum_inner_mul_inner,← b.tsum_inner_mul_inner]
  apply tsum_congr
  intro n
  have hu := unboundedDiagonalOperator_graph b w u n
  have hv := unboundedDiagonalOperator_graph b w v n
  simp only [b.repr_apply_apply] at hu hv
  rw [real_inner_comm (b n) (unboundedDiagonalOperator b w u),hu,hv]
  rw [real_inner_comm (b n) (u:E)]
  ring

variable [CompleteSpace E]

/-- Equality with mathlib's unbounded adjoint. The full weighted-square summability domain is
essential to this assertion.

The identity `(unboundedDiagonalOperator b w).adjoint=unboundedDiagonalOperator b w`.
-/
theorem unboundedDiagonalOperator_selfAdjoint (b : HilbertBasis ℕ ℝ E) (w : ℕ → ℝ) :
    (unboundedDiagonalOperator b w).adjoint=unboundedDiagonalOperator b w := by
  let A := unboundedDiagonalOperator b w
  have hd : Dense (A.domain : Set E) := unboundedDiagonalDomain_dense b w
  have hf := A.adjoint_isFormalAdjoint hd
  apply le_antisymm
  · refine ⟨?_,?_⟩
    · intro u hu
      refine ⟨A.adjoint ⟨u,hu⟩,?_⟩
      intro n
      have h := hf ⟨u,hu⟩ ⟨b n,unboundedDiagonalDomain_basis b w n⟩
      rw [unboundedDiagonalOperator_basis] at h
      simpa only [b.repr_apply_apply,real_inner_smul_right,real_inner_comm] using h
    · intro u v huv
      symm
      apply UnboundedDiagonalGraph.unique (unboundedDiagonalOperator_graph b w v)
      intro n
      have h := hf u ⟨b n,unboundedDiagonalDomain_basis b w n⟩
      rw [unboundedDiagonalOperator_basis] at h
      rw [← huv]
      simpa only [b.repr_apply_apply,real_inner_smul_right,real_inner_comm] using h
  · exact (unboundedDiagonalOperator_symmetric b w).le_adjoint hd

omit [CompleteSpace E] in

end
end PersymmetricExtremals.Chains.Continuum
