import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! A measure-preserving measurable bijection induces an L² unitary.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- A measure-preserving measurable bijection induces an L² unitary. -/
def measureUnitary (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) :
    Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ e he) (by
    intro f
    refine ⟨Lp.compMeasurePreserving e.symm (he.symm e) f,?_⟩
    change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving e.symm (he.symm e) f)=f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have hi : (e.symm ∘ e)=id := by funext x; exact e.symm_apply_apply x
    simp only [hi,Lp.compMeasurePreserving_id_apply])

/-- The identity `measureUnitary e he f=ᵐ[μ] f ∘ e`. -/
theorem measureUnitary_ae (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (f : Lp ℝ 2 ν) :
    measureUnitary e he f=ᵐ[μ] f ∘ e := Lp.coeFn_compMeasurePreserving f he

end
end PersymmetricExtremals.Chains.Continuum
