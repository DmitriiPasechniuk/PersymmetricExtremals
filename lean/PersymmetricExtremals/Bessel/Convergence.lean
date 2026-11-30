import PersymmetricExtremals.Bessel.Coefficients

/-! The normalized coefficients form a convergent power series
at every complex spectral argument. A formal multilinear power series with
infinite radius is supplied, so termwise analytic arguments can
use the sum and its coefficients together.
Source: the infinite-radius regularized hypergeometric series in mathlib.
-/
namespace PersymmetricExtremals.Bessel
noncomputable section
open Complex Set Filter FormalMultilinearSeries
open scoped Nat Topology
set_option backward.isDefEq.respectTransparency false

/-- The normalized Bessel coefficient series sums to the defined function at every complex point.
-/
theorem normalized_hasSum (a z : ℂ) :
    HasSum (fun n => coefficient a n*z^n) (normalized a z) := by
  -- This proves convergence of the series, not only an identity of `tsum` values.
  let p := regularizedHGFunSeries (0:Multiset ℂ) {a+1}
  have hp : 0<p.radius := by rw [show p.radius=⊤ from radius a]; exact ENNReal.zero_lt_top
  have hz : -z/4∈Metric.eball (0:ℂ) p.radius := by rw [show p.radius=⊤ from radius a]; simp
  have h := ((p.hasFPowerSeriesOnBall hp).hasSum hz).mul_left (Gamma (a+1))
  simp only [zero_add] at h
  convert h using 1
  · funext n
    rw [show p n (fun _ => -z/4)=regularizedHGFunCoeff 0 {a+1} n*(-z/4)^n by
      exact ofScalars_apply_eq (regularizedHGFunCoeff 0 {a+1}) (-z/4) n]
    unfold coefficient
    rw [show -z/4=(-1/4:ℂ)*z by ring,mul_pow]
    ring
  · rfl

/-- The normalized Bessel coefficient power series is absolutely summable at every complex point.
-/
theorem normalized_norm_summable (a z : ℂ) : Summable (fun n => ‖coefficient a n*z^n‖) :=
  (normalized_hasSum a z).summable.norm

end
end PersymmetricExtremals.Bessel
