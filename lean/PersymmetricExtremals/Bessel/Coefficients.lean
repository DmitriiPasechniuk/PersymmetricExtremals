import PersymmetricExtremals.Bessel.Series
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The first normalized coefficients and the central spectral
derivative are proved from the convergent entire function. The
coefficient recurrence is also expressed as the normalized Bessel
differential-equation coefficient identity for every degree.
Source: DLMF 10.2.2 and the mathlib hypergeometric power series.
-/
namespace PersymmetricExtremals.Bessel
noncomputable section
open Complex Set Filter
open scoped Nat Topology
set_option backward.isDefEq.respectTransparency false

/-- The zeroth coefficient of the normalized Bessel series is one in the stated order range.
-/
theorem coefficient_zero {a : ℂ} (ha : -1<a.re) : coefficient a 0=1 := by
  have hg : Gamma (a+1)≠0 := by simpa only [Nat.cast_zero,add_zero] using (order_nonzero ha 0).2
  simp [coefficient_formula,hg]

/-- The exact first spectral coefficient of the normalized entire Bessel function.
-/
theorem coefficient_one {a : ℂ} (ha : -1<a.re) : coefficient a 1=-1/(4*(a+1)) := by
  simpa only [Nat.cast_zero,zero_add,add_zero,mul_one,coefficient_zero ha] using coefficient_succ ha 0

/-- The coefficients satisfy every coefficient equation of the normalized spectral Bessel ODE.
-/
theorem coefficient_equation {a : ℂ} (ha : -1<a.re) (n : ℕ) :
    4*(n+1)*(a+1+n)*coefficient a (n+1)+coefficient a n=0 := by
  rw [coefficient_succ ha]
  have hn : (n:ℂ)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero n)
  field_simp [hn,(order_nonzero ha n).1]
  ring

/-- The derivative of the normalized entire function at zero.
-/
theorem normalized_hasDerivAt_zero {a : ℂ} (ha : -1<a.re) :
    HasDerivAt (normalized a) (-1/(4*(a+1))) 0 := by
  -- The derivative comes from the convergent power series.
  let p := regularizedHGFunSeries (0:Multiset ℂ) {a+1}
  have hp : 0<p.radius := by rw [show p.radius=⊤ from radius a]; exact ENNReal.zero_lt_top
  have h := (p.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt.hasDerivAt
  have he : p 1 (fun _ => 1)=regularizedHGFunCoeff 0 {a+1} 1 := by
    simp [p,regularizedHGFunSeries]
  rw [he] at h
  have harg : HasDerivAt (fun z : ℂ => -z/4) (-1/4) 0 := by
    simpa only [Pi.neg_apply,id_eq] using ((hasDerivAt_id (0:ℂ)).neg).div_const 4
  have h' : HasDerivAt p.sum (regularizedHGFunCoeff 0 {a+1} 1) (-0/4) := by
    simpa only [neg_zero,zero_div] using h
  have hc := (h'.comp (0:ℂ) harg).const_mul (Gamma (a+1))
  have hec : Gamma (a+1)*(regularizedHGFunCoeff 0 {a+1} 1*(-1/4))=coefficient a 1 := by
    unfold coefficient
    ring
  rw [hec,coefficient_one ha] at hc
  exact hc

end
end PersymmetricExtremals.Bessel
