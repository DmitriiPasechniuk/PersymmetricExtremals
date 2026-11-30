import PersymmetricExtremals.Chains.Continuum.TraceBound

/-! The nuclear norm in its finite-frame dual definition.
Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus. The
needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open scoped InnerProductSpace BigOperators ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The nuclear norm in its finite-frame dual definition. Using ENNReal records infinite norm
instead of silently assigning zero to a divergent supremum.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
def nuclearNorm (T : E →L[ℝ] E) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ u : Fin n → E, ⨆ v : Fin n → E,
    ⨆ (_ : Orthonormal ℝ u), ⨆ (_ : Orthonormal ℝ v),
      ENNReal.ofReal |∑ i, inner ℝ (u i) (T (v i))|

/-- An operator is trace class when its nuclear norm is finite.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
def IsTraceClass (T : E →L[ℝ] E) : Prop := nuclearNorm T < ⊤

/-- The bound `nuclearNorm T ≤ ENNReal.ofReal C`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem nuclearNorm_le_of_traceBound {T : E →L[ℝ] E} {C : ℝ} (h : TraceBound T C) :
    nuclearNorm T ≤ ENNReal.ofReal C := by
  simp only [nuclearNorm, iSup_le_iff]
  intro n u v hu hv
  exact ENNReal.ofReal_le_ofReal (h n u v hu hv)

/-- A nuclear-norm bound `C` is a trace bound.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem traceBound_of_nuclearNorm_le {T : E →L[ℝ] E} {C : ℝ} (hC : 0 ≤ C)
    (h : nuclearNorm T ≤ ENNReal.ofReal C) : TraceBound T C := by
  intro n u v hu hv
  have hl : ENNReal.ofReal |∑ i, inner ℝ (u i) (T (v i))| ≤ nuclearNorm T := by
    exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le v
      (le_iSup_of_le hu (le_iSup_of_le hv le_rfl))))
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp (hl.trans h)

/-- The trace-class property: `IsTraceClass T`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem TraceBound.isTraceClass {T : E →L[ℝ] E} {C : ℝ} (h : TraceBound T C) : IsTraceClass T :=
  (nuclearNorm_le_of_traceBound h).trans_lt ENNReal.ofReal_lt_top

/-- The trace-class property: `IsTraceClass (densityOperator m)`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem densityOperator_isTraceClass {m : ℝ → ℝ} (hm : MeasureTheory.Integrable m) :
    IsTraceClass (densityOperator m) := (densityOperator_traceBound hm).isTraceClass

end
end PersymmetricExtremals.Chains.Continuum
