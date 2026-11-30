import PersymmetricExtremals.Chains.Continuum.NuclearNorm

/-! Nuclear Algebra.
Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus. The
needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open scoped InnerProductSpace BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bound `0 ≤ C`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem TraceBound.nonneg {T : E →L[ℝ] E} {C : ℝ} (h : TraceBound T C) : 0 ≤ C := by
  have hz : Orthonormal ℝ (fun _ : Fin 0 => (0 : E)) := Orthonormal.of_isEmpty _
  simpa using h 0 _ _ hz hz

/-- The bound `‖T‖ ≤ C`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem TraceBound.opNorm_le {T : E →L[ℝ] E} {C : ℝ} (h : TraceBound T C) : ‖T‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm h.nonneg
  intro x hx
  by_cases hz : T x = 0
  · simpa only [hz, norm_zero] using h.nonneg
  have hn : ‖T x‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hu : ‖‖T x‖⁻¹ • T x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hn]
  have huf : Orthonormal ℝ (fun _ : Fin 1 => ‖T x‖⁻¹ • T x) :=
    orthonormal_subsingleton_iff.mpr (fun _ => hu)
  have hxf : Orthonormal ℝ (fun _ : Fin 1 => x) := orthonormal_subsingleton_iff.mpr (fun _ => hx)
  have hb := h 1 _ _ huf hxf
  have he : inner ℝ (‖T x‖⁻¹ • T x) (T x) = ‖T x‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  simpa only [Fin.sum_univ_one, he, abs_of_nonneg (norm_nonneg _)] using hb

/-- A trace-class operator is bounded in trace by its nuclear norm.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem IsTraceClass.traceBound {T : E →L[ℝ] E} (h : IsTraceClass T) :
    TraceBound T (nuclearNorm T).toReal := by
  apply traceBound_of_nuclearNorm_le ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_toReal (ne_of_lt h)]

/-- The identity `nuclearNorm (0 : E →L[ℝ] E) = 0`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem nuclearNorm_zero : nuclearNorm (0 : E →L[ℝ] E) = 0 := by
  apply le_antisymm _ bot_le
  apply (nuclearNorm_le_of_traceBound (C := 0) ?_).trans_eq (by simp)
  intro n u v hu hv
  simp

/-- The trace-class property: `IsTraceClass (0 : E →L[ℝ] E)`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem IsTraceClass.zero : IsTraceClass (0 : E →L[ℝ] E) := by
  unfold IsTraceClass
  rw [nuclearNorm_zero]
  exact ENNReal.zero_lt_top

/-- The trace-class property: `IsTraceClass (S+T)`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem IsTraceClass.add {S T : E →L[ℝ] E} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    IsTraceClass (S+T) := (hS.traceBound.add hT.traceBound).isTraceClass

/-- The trace-class property: `IsTraceClass (c • T)`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem IsTraceClass.smul {T : E →L[ℝ] E} (hT : IsTraceClass T) (c : ℝ) :
    IsTraceClass (c • T) := (hT.traceBound.smul c).isTraceClass

/-- The bound `(nuclearNorm T).toReal ≤ C`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem nuclearNorm_toReal_le {T : E →L[ℝ] E} {C : ℝ} (h : TraceBound T C) :
    (nuclearNorm T).toReal ≤ C := by
  have hn := nuclearNorm_le_of_traceBound h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq (ENNReal.toReal_ofReal h.nonneg)

/-- The bound `(nuclearNorm (S+T)).toReal ≤ (nuclearNorm S).toReal +
(nuclearNorm T).toReal`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem nuclearNorm_toReal_add_le {S T : E →L[ℝ] E} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    (nuclearNorm (S+T)).toReal ≤ (nuclearNorm S).toReal + (nuclearNorm T).toReal :=
  nuclearNorm_toReal_le (hS.traceBound.add hT.traceBound)

/-- The identity `(nuclearNorm (c • T)).toReal = |c| * (nuclearNorm T).toReal`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem nuclearNorm_toReal_smul {T : E →L[ℝ] E} (hT : IsTraceClass T) (c : ℝ) :
    (nuclearNorm (c • T)).toReal = |c| * (nuclearNorm T).toReal := by
  apply le_antisymm (nuclearNorm_toReal_le (hT.traceBound.smul c))
  by_cases hc : c = 0
  · simp [hc]
  have h := nuclearNorm_toReal_le ((hT.smul c).traceBound.smul c⁻¹)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
  have ha : 0 < |c| := abs_pos.mpr hc
  have := mul_le_mul_of_nonneg_left h ha.le
  simpa only [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha), one_mul] using this

/-- The equivalence `(nuclearNorm T).toReal = 0 ↔ T = 0`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem nuclearNorm_toReal_eq_zero_iff {T : E →L[ℝ] E} (hT : IsTraceClass T) :
    (nuclearNorm T).toReal = 0 ↔ T = 0 := by
  constructor
  · intro h
    exact norm_eq_zero.mp (le_antisymm (h ▸ hT.traceBound.opNorm_le) (norm_nonneg _))
  · intro h
    simp [h, nuclearNorm_zero]

end
end PersymmetricExtremals.Chains.Continuum
