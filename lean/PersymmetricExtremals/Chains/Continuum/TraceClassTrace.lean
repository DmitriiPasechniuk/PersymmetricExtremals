import PersymmetricExtremals.Chains.Continuum.TraceClassSpace
import PersymmetricExtremals.Chains.Continuum.BasisTrace

/-! The trace is a continuous functional of norm at most one for the nuclear norm, so the
trace commutes with Bochner integration.
Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for trace-class
operators. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open scoped InnerProductSpace BigOperators
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Absolute summability of the diagonal of any nuclear operator in every Hilbert basis. Signs are
placed in a second orthonormal frame.

Summability: `Summable (fun i => |inner ℝ (b i) (T.val (b i))|) ∧ (∑'
i, |inner ℝ (b i) (T.val (b i))|) ≤ ‖T‖`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
theorem traceClass_diagonal_summable {ι : Type*} (b : HilbertBasis ι ℝ E)
    (T : TraceClassOperator E) :
    Summable (fun i => |inner ℝ (b i) (T.val (b i))|) ∧
      (∑' i, |inner ℝ (b i) (T.val (b i))|) ≤ ‖T‖ := by
  classical
  let d := fun i => inner ℝ (b i) (T.val (b i))
  have hb (s : Finset ι) : (∑ i ∈ s, |d i|) ≤ ‖T‖ := by
    let e := s.equivFin
    let f : Fin s.card → ι := fun i => (e.symm i : ι)
    have hf : Function.Injective f := fun i j h => e.symm.injective (Subtype.ext h)
    let u : Fin s.card → E := fun i => b (f i)
    let v : Fin s.card → E := fun i => if 0 ≤ d (f i) then u i else -u i
    have hu : Orthonormal ℝ u := b.orthonormal.comp f hf
    have hv : Orthonormal ℝ v := hu.orthonormal_of_forall_eq_or_eq_neg (fun i => by
      dsimp [v]
      split_ifs <;> simp)
    have hi (i : Fin s.card) : inner ℝ (u i) (T.val (v i)) = |d (f i)| := by
      dsimp [v]
      split_ifs with h
      · exact (abs_of_nonneg h).symm
      · simp only [map_neg, inner_neg_right]
        exact (abs_of_neg (lt_of_not_ge h)).symm
    have h := T.property.traceBound s.card u v hu hv
    simp only [hi] at h
    rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at h
    have hr : (∑ i : Fin s.card, |d (f i)|) = ∑ i ∈ s, |d i| := by
      rw [← e.sum_comp (fun i => |d (f i)|)]
      simp only [f, e.symm_apply_apply]
      have hz : s.attach = (Finset.univ : Finset s) := by ext; simp
      simpa only [hz] using s.sum_attach (fun i => |d i|)
    rwa [hr] at h
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) hb,
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) hb⟩

namespace TraceClassOperator
variable {ι : Type*} (b : HilbertBasis ι ℝ E)

/-- The trace `T ↦ ∑' i, ⟪b i, T (b i)⟫` in the Hilbert basis `b`, as a linear functional.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
def traceLinear : TraceClassOperator E →ₗ[ℝ] ℝ where
  toFun T := ∑' i, inner ℝ (b i) (T.val (b i))
  map_add' S T := by
    simp only [val_add, add_apply, inner_add_right]
    exact (traceClass_diagonal_summable b S).1.of_abs.tsum_add
      (traceClass_diagonal_summable b T).1.of_abs
  map_smul' c T := by
    simp only [val_smul, smul_apply, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]
    exact tsum_mul_left

/-- The trace is a continuous functional of norm at most one for the nuclear norm, enabling trace
to commute with Bochner integration.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
def trace : TraceClassOperator E →L[ℝ] ℝ := (traceLinear b).mkContinuous 1 (fun T => by
  change ‖∑' i, inner ℝ (b i) (T.val (b i))‖ ≤ 1*‖T‖
  rw [one_mul]
  have hs : Summable (fun i => ‖inner ℝ (b i) (T.val (b i))‖) := by
    simpa only [Real.norm_eq_abs] using (traceClass_diagonal_summable b T).1
  exact (norm_tsum_le_tsum_norm hs).trans
    (by simpa only [Real.norm_eq_abs] using (traceClass_diagonal_summable b T).2))

/-- The identity `trace b T = ∑' i, inner ℝ (b i) (T.val (b i))`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
@[simp] theorem trace_apply (T : TraceClassOperator E) :
    trace b T = ∑' i, inner ℝ (b i) (T.val (b i)) := rfl

end TraceClassOperator
end
end PersymmetricExtremals.Chains.Continuum
