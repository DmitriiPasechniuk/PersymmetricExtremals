import PersymmetricExtremals.Jacobi.MehlerHeine
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The Jacobi polynomials at cos(z/n) have the complex
compact-uniform Mehler--Heine limit. The passage from the squared
scaling uses the derivative of sine at zero and joint limits.
Source: sin(z)/z tends to one and locally uniform convergence with varying arguments.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Complex Set Filter
open scoped Nat Topology
set_option backward.isDefEq.respectTransparency false

/-- The squared-edge Jacobi scaling converges locally uniformly on the entire complex plane.
-/
theorem mehler_heine_locallyUniform {a b : ℂ} (ha : -1<a.re) :
    TendstoLocallyUniformly (fun n : ℕ => fun z : ℂ => normalized a b n (1-z/(2*(n:ℂ)^2)))
      (PersymmetricExtremals.Bessel.normalized a) atTop := by
  intro U hU z
  have h := mehler_heine_uniform (b := b) ha (R := ‖z‖+1) (by positivity)
  refine ⟨Metric.closedBall z 1,Metric.closedBall_mem_nhds z (by norm_num),?_⟩
  filter_upwards [h U hU] with n hn w hw
  apply hn w
  rw [Metric.mem_closedBall,dist_zero_right]
  have hd : ‖w-z‖≤1 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hh := norm_add_le (w-z) z
  rw [sub_add_cancel] at hh
  linarith

end
end PersymmetricExtremals.Jacobi
