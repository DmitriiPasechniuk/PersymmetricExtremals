import PersymmetricExtremals.Jacobi.CosineMehlerHeine
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Order.Compact

/-! The squared-edge Jacobi functions converge together with their
complex derivatives on every compact set. Compacts disjoint from
the Bessel zero set eventually contain no finite Jacobi zero.
Source: the Weierstrass differentiation theorem for locally
uniform holomorphic limits, applied to the Mehler--Heine limit.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The complex derivatives of the squared-edge Jacobi family converge locally uniformly to the Bessel derivative.
-/
theorem mehler_heine_deriv_locallyUniform {a b : ℂ} (ha : -1<a.re) :
    TendstoLocallyUniformly
      (fun n : ℕ => deriv (fun z : ℂ => normalized a b n (1-z/(2*(n:ℂ)^2))))
      (deriv (PersymmetricExtremals.Bessel.normalized a)) atTop := by
  have heach (n : ℕ) : DifferentiableOn ℂ
      (fun z : ℂ => normalized a b n (1-z/(2*(n:ℂ)^2))) univ := by
    intro z _
    have harg : DifferentiableAt ℂ (fun w : ℂ => 1-w/(2*(n:ℂ)^2)) z := by fun_prop
    have hcomp := (normalized_analytic a b n (1-z/(2*(n:ℂ)^2))).differentiableAt.comp z harg
    exact hcomp.differentiableWithinAt
  have hlocal := tendstoLocallyUniformlyOn_univ.mpr (mehler_heine_locallyUniform (b := b) ha)
  have hD := hlocal.deriv (Eventually.of_forall heach) isOpen_univ
  simpa only [Function.comp_def] using tendstoLocallyUniformlyOn_univ.mp hD

/-- The scaled Jacobi complex derivatives converge uniformly on every complex compact set.
-/
theorem mehler_heine_deriv_uniform {a b : ℂ} (ha : -1<a.re) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n : ℕ => deriv (fun z : ℂ => normalized a b n (1-z/(2*(n:ℂ)^2))))
      (deriv (PersymmetricExtremals.Bessel.normalized a)) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  exact (tendstoLocallyUniformlyOn_univ.mpr (mehler_heine_deriv_locallyUniform ha)).mono (subset_univ K)

/-- A compact set containing no Bessel zero eventually contains no scaled finite Jacobi zero.
-/
theorem scaled_nonvanishing_compact {a b : ℂ} (ha : -1<a.re) {K : Set ℂ}
    (hK : IsCompact K) (hzero : ∀ z∈K,PersymmetricExtremals.Bessel.normalized a z≠0) :
    ∀ᶠ n:ℕ in atTop,∀ z∈K,normalized a b n (1-z/(2*(n:ℂ)^2))≠0 := by
  have hc : ContinuousOn (fun z => ‖PersymmetricExtremals.Bessel.normalized a z‖) K :=
    fun z _ => (PersymmetricExtremals.Bessel.normalized_analytic a z).continuousAt.norm.continuousWithinAt
  obtain ⟨δ,hδ,hbound⟩ := hK.exists_forall_le' hc (fun z hz => norm_pos_iff.mpr (hzero z hz))
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((tendstoLocallyUniformlyOn_univ.mpr (mehler_heine_locallyUniform (b := b) ha)).mono (subset_univ K))
  have herror := (Metric.tendstoUniformlyOn_iff.mp hu) (δ/2) (by positivity)
  filter_upwards [herror] with n hn z hz hfinite
  have h := hn z hz
  rw [hfinite,dist_zero_right] at h
  linarith [hbound z hz]

end
end PersymmetricExtremals.Jacobi
