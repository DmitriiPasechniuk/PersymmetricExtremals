import PersymmetricExtremals.Chains.SineContinuum.AxisAAsymptotics
import PersymmetricExtremals.Chains.SineContinuum.AxisLegendrePairingConvergence

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

/-- The Lagrange identity for the third-order operator with explicit boundary form. -/
theorem axisThirdOrder_lagrange {F G : ℝ → ℝ}
    (hF : ∀ u > 0, DifferentiableAt ℝ F u ∧ DifferentiableAt ℝ (deriv F) u ∧
      DifferentiableAt ℝ (deriv (deriv F)) u)
    (hG : ∀ u > 0, DifferentiableAt ℝ G u ∧ DifferentiableAt ℝ (deriv G) u ∧
      DifferentiableAt ℝ (deriv (deriv G)) u) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x => F x*deriv (deriv G) x - deriv F x*deriv G x +
        deriv (deriv F) x*G x + F x*G x/sinh x^2)
      (F u*axisThirdOrder G u + G u*axisThirdOrder F u) u := by
  have h := axisAppellBoundary_hasDerivAt (F := F) (G := G) hF hG hu
  have he : axisAppellBoundary F G = fun x => F x*deriv (deriv G) x - deriv F x*deriv G x +
      deriv (deriv F) x*G x + F x*G x/sinh x^2 := by
    funext x
    unfold axisAppellBoundary axisPotential
    by_cases hx : sinh x = 0
    · simp [hx]
    · field_simp
      ring
  rwa [he] at h

end
end PersymmetricExtremals.Chains.SineContinuum
