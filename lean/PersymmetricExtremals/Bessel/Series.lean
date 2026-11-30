import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Tactic

/-! The normalized Bessel function is defined in its spectral variable z, so
its positive zeros are j_(alpha,k)^2. The regularized 0F1
series supplies convergence and complex analyticity everywhere.
Source: the Bessel power series, DLMF 10.2.2, realized by the regularized hypergeometric function of mathlib.
-/
namespace PersymmetricExtremals.Bessel
noncomputable section
open Complex Set Filter
open scoped Nat Topology
set_option backward.isDefEq.respectTransparency false

/-- The entire normalized Bessel function in the spectral variable.
-/
def normalized (a z : ℂ) : ℂ :=
  Gamma (a+1)*regularizedHGFun 0 {a+1} (-z/4)

/-- The coefficients of the normalized Bessel spectral power series.
-/
def coefficient (a : ℂ) (n : ℕ) : ℂ :=
  Gamma (a+1)*(-1/4:ℂ)^n*regularizedHGFunCoeff 0 {a+1} n

/-- The regularized 0F1 series has infinite convergence radius for every order.
-/
theorem radius (a : ℂ) : (regularizedHGFunSeries 0 {a+1}).radius=⊤ := by
  apply radius_regularizedHGFunSeries_eq_top
  simp

/-- The normalized Bessel function is analytic at every complex spectral argument.
-/
theorem normalized_analytic (a z : ℂ) : AnalyticAt ℂ (normalized a) z := by
  -- Infinite radius supplies analyticity of the sum.
  have h : AnalyticAt ℂ (regularizedHGFun 0 {a+1}) (-z/4) := by
    apply (regularizedHGFunSeries (0:Multiset ℂ) {a+1}).analyticOnNhd
    rw [radius]
    simp
  exact analyticAt_const.mul (h.comp (f := fun w : ℂ => -w/4)
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ => -w/4) z))

/-- Every normalized Bessel coefficient has the exact Gamma and factorial formula.
-/
theorem coefficient_formula (a : ℂ) (n : ℕ) :
    coefficient a n=Gamma (a+1)*(-1/4:ℂ)^n/((n.factorial:ℂ)*Gamma (a+1+n)) := by
  simp [coefficient,regularizedHGFunCoeff,div_eq_mul_inv]

/-- The normalized Bessel function is the sum of its spectral power series at every complex point.
-/
theorem normalized_eq_tsum (a z : ℂ) : normalized a z=∑' n,coefficient a n*z^n := by
  -- The infinite radius established above ensures that this series converges everywhere.
  unfold normalized regularizedHGFun regularizedHGFunSeries FormalMultilinearSeries.sum
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [FormalMultilinearSeries.ofScalars_apply_eq]
  simp only [smul_eq_mul,coefficient]
  rw [show -z/4=(-1/4:ℂ)*z by ring,mul_pow]
  ring

/-- The admissible real-order range gives a nonzero Gamma normalization and nonzero recurrence denominators.
-/
theorem order_nonzero {a : ℂ} (ha : -1<a.re) (n : ℕ) :
    a+1+n≠0 ∧ Gamma (a+1+n)≠0 := by
  have hp : 0<(a+1+n).re := by
    simp only [add_re,one_re,natCast_re]
    have hn : (0:ℝ)≤n := Nat.cast_nonneg n
    linarith
  exact ⟨fun h => by rw [h,zero_re] at hp; exact lt_irrefl _ hp,Gamma_ne_zero_of_re_pos hp⟩

/-- The normalized function has its required nonzero central value throughout the stated order range.
-/
theorem normalized_zero {a : ℂ} (ha : -1<a.re) : normalized a 0=1 := by
  rw [normalized_eq_tsum]
  have hg : Gamma (a+1)≠0 := by simpa only [Nat.cast_zero,add_zero] using (order_nonzero ha 0).2
  rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn,mul_zero])]
  simp [coefficient_formula,hg]

/-- Every normalized coefficient satisfies the Bessel differential-equation recurrence.
-/
theorem coefficient_succ {a : ℂ} (ha : -1<a.re) (n : ℕ) :
    coefficient a (n+1)=-coefficient a n/(4*(n+1)*(a+1+n)) := by
  -- The order range excludes every zero denominator.
  have hshift := (order_nonzero ha n).1
  have hneq : a+1≠-(n:ℂ) := by intro hz; apply hshift; rw [hz,neg_add_cancel]
  have h := regularizedHGFunCoeff_add_one (a := (0:Multiset ℂ)) (b := {a+1}) (n := n)
    (by simpa only [Multiset.mem_singleton] using fun k hk => hk ▸ hneq)
  simp only [Multiset.map_zero,Multiset.prod_zero,Multiset.map_singleton,Multiset.prod_singleton] at h
  unfold coefficient
  rw [h,pow_succ]
  field_simp

end
end PersymmetricExtremals.Bessel
