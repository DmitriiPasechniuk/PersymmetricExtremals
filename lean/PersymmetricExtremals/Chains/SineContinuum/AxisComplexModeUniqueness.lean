import PersymmetricExtremals.Chains.SineContinuum.AxisModeUniqueness
import Mathlib.Analysis.Complex.RealDeriv

namespace PersymmetricExtremals.Chains.SineContinuum

open Filter Set
open scoped Topology

noncomputable section

private theorem axisComplexMode_comp {f : ℝ → ℂ}
    (hf : ∀ u>0, DifferentiableAt ℝ f u ∧
      HasDerivAt (deriv f) ((axisPotential u:ℂ)*f u) u)
    (L : ℂ →L[ℝ] ℝ) : AxisSecondOrderEquation axisPotential (L ∘ f) := by
  intro u hu
  have h {x : ℝ} (hx : 0<x) : HasDerivAt (L ∘ f) (L (deriv f x)) x :=
    L.hasFDerivAt.comp_hasDerivAt x (hf x hx).1.hasDerivAt
  have hE : deriv (L ∘ f) =ᶠ[𝓝 u] (fun x => L (deriv f x)) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact (h hx).deriv
  refine ⟨(h hu).differentiableAt,?_⟩
  have hD := (L.hasFDerivAt.comp_hasDerivAt u (hf u hu).2).congr_of_eventuallyEq hE
  apply hD.congr_deriv
  rw [← Complex.real_smul,map_smul,smul_eq_mul]
  rfl

private theorem axisComplexMode_small_comp {f : ℝ → ℂ}
    (hs : Tendsto (fun u => f u/(Real.sqrt u:ℂ)) (𝓝[>] 0) (𝓝 0))
    (L : ℂ →L[ℝ] ℝ) :
    Tendsto (fun u => (L ∘ f) u/Real.sqrt u) (𝓝[>] 0) (𝓝 0) := by
  have h := L.continuous.continuousAt.tendsto.comp hs
  rw [map_zero] at h
  apply h.congr
  intro u
  change L (f u/(Real.sqrt u:ℂ))=L (f u)/Real.sqrt u
  calc
    _ = L ((Real.sqrt u)⁻¹ • f u) := by
      rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm (f u)]
    _ = _ := by rw [map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- A complex solution of the zero-mode equation with remainder
  `o(√u)` vanishes on the positive imaginary axis. -/
theorem axisComplexZeroMode_eq_zero_of_small {f : ℝ → ℂ}
    (hf : ∀ u>0, DifferentiableAt ℝ f u ∧
      HasDerivAt (deriv f) ((axisPotential u:ℂ)*f u) u)
    (hs : Tendsto (fun u => f u/(Real.sqrt u:ℂ)) (𝓝[>] 0) (𝓝 0)) :
    ∀ u>0, f u=0 := by
  intro u hu
  have hR := axisZeroMode_eq_zero_of_small (axisComplexMode_comp hf Complex.reCLM)
    (axisComplexMode_small_comp hs Complex.reCLM) u hu
  have hI := axisZeroMode_eq_zero_of_small (axisComplexMode_comp hf Complex.imCLM)
    (axisComplexMode_small_comp hs Complex.imCLM) u hu
  exact Complex.ext hR hI

end
end PersymmetricExtremals.Chains.SineContinuum
