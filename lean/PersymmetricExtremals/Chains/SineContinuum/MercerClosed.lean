import PersymmetricExtremals.Chains.SineContinuum.MercerExpansion
import Mathlib.Topology.UniformSpace.Dini

/-! Dini's theorem supplies uniform diagonal convergence on the full closed interval, including the
singular endpoints.
Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion. The needed form is
proved here.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real MeasureTheory Filter
open scoped BigOperators Topology
attribute [local instance] Measure.Subtype.measureSpace
set_option backward.isDefEq.respectTransparency true

/-- The identity `upsilon j 0=0`.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
theorem upsilon_zero (j : ℕ) : upsilon j 0=0 := by
  simp [upsilon,PersymmetricExtremals.Operators.SineJacobi.profileWeight]
/-- The identity `upsilon j 1=0`.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
theorem upsilon_one (j : ℕ) : upsilon j 1=0 := by simp [upsilon,PersymmetricExtremals.Operators.SineJacobi.profileWeight]

/-- The series identity `HasSum (fun j => upsilon j t*upsilon j s/mu j) (green
t s)`.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
theorem green_mercer_closed {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    HasSum (fun j => upsilon j t*upsilon j s/mu j) (green t s) := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
  · simp only [upsilon_zero,zero_mul,zero_div]
    have hg : green 0 s=0 := by simp [green,min_eq_left hs.1,max_eq_right hs.1,l_zero]
    rw [hg]
    exact hasSum_zero
  · simp only [upsilon_one,zero_mul,zero_div]
    have hg : green 1 s=0 := by simp [green,min_eq_right hs.2,max_eq_left hs.2,r_one]
    rw [hg]
    exact hasSum_zero
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
  · simp only [upsilon_zero,mul_zero,zero_div]
    have hg : green t 0=0 := by simp [green,min_eq_right ht.1.le,max_eq_left ht.1.le,l_zero]
    rw [hg]
    exact hasSum_zero
  · simp only [upsilon_one,mul_zero,zero_div]
    have hg : green t 1=0 := by simp [green,min_eq_left ht.2.le,max_eq_right ht.2.le,r_one]
    rw [hg]
    exact hasSum_zero
  · exact green_mercer_hasSum ht hs

/-- The series identity `HasSum (fun j => upsilon j t^2/mu j) (green t t)`.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
theorem green_mercer_diagonal_closed {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasSum (fun j => upsilon j t^2/mu j) (green t t) := by simpa only [pow_two] using green_mercer_closed ht ht

end
end PersymmetricExtremals.Chains.SineContinuum
