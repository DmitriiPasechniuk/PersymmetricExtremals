import PersymmetricExtremals.Chains.SineContinuum.LegendreNorm
import PersymmetricExtremals.Chains.SineContinuum.LegendrePolynomialBasis
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! A complete Hilbert basis, with exact normalized polynomial representatives in Lebesgue L².
Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Polynomial Real MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Measure.Subtype.measureSpace

/-- The closed unit interval `[0, 1]`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
abbrev LegendreInterval := Icc (0:ℝ) 1
/-- The Hilbert space `L²(0, 1)`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
abbrev LegendreSpace := Lp ℝ 2 (volume : Measure LegendreInterval)

/-- The instance `IsFiniteMeasure (volume : Measure
LegendreInterval)`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
instance legendreInterval_finiteMeasure : IsFiniteMeasure (volume : Measure LegendreInterval) := by
  constructor
  rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- The embedding of real polynomials into `L²(0, 1)`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
def polynomialL2 : Polynomial ℝ →ₗ[ℝ] LegendreSpace :=
  (ContinuousMap.toLp 2 volume ℝ).toLinearMap.comp
    (Polynomial.toContinuousMapOnAlgHom LegendreInterval).toLinearMap

/-- The identity `polynomialL2 p=ᵐ[volume] (fun x : LegendreInterval => p.eval x)`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem polynomialL2_ae (p : Polynomial ℝ) :
    polynomialL2 p=ᵐ[volume] (fun x : LegendreInterval => p.eval x) :=
  ContinuousMap.coeFn_toLp volume (p.toContinuousMapOn LegendreInterval)

/-- The identity `inner ℝ (polynomialL2 p) (polynomialL2 q)=polynomialIntegral (p*q)`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem polynomialL2_inner (p q : Polynomial ℝ) :
    inner ℝ (polynomialL2 p) (polynomialL2 q)=polynomialIntegral (p*q) := by
  rw [L2.inner_def]
  have he : (fun x : LegendreInterval => inner ℝ (polynomialL2 p x) (polynomialL2 q x))=ᵐ[volume]
      (fun x : LegendreInterval => p.eval (x:ℝ)*q.eval (x:ℝ)) := by
    filter_upwards [polynomialL2_ae p,polynomialL2_ae q] with x hp hq
    rw [hp,hq]
    change q.eval (x:ℝ)*p.eval (x:ℝ)=p.eval (x:ℝ)*q.eval (x:ℝ)
    ring
  rw [integral_congr_ae he]
  rw [integral_subtype (s := Icc (0:ℝ) 1) measurableSet_Icc (fun x : ℝ => p.eval x*q.eval x)]
  change (∫ x in Icc (0:ℝ) 1, p.eval (x:ℝ)*q.eval (x:ℝ))=(∫ x in (0:ℝ)..1, (p*q).eval x)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
  simp only [eval_mul]

/-- Polynomials are dense in `L²(0, 1)`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem polynomialL2_denseRange : DenseRange polynomialL2 := by
  have hp : DenseRange (Polynomial.toContinuousMapOnAlgHom LegendreInterval) := by
    rw [denseRange_iff_closure_range,← polynomialFunctions_coe,
      ← Subalgebra.topologicalClosure_coe,polynomialFunctions.topologicalClosure]
    rfl
  exact (ContinuousMap.toLp_denseRange ℝ volume (p := 2) ℝ (by norm_num)).comp hp
    (ContinuousMap.toLp 2 volume ℝ).continuous

/-- The normalized shifted Legendre polynomial `√(2n+1) P̃_n` in `L²(0, 1)`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
def normalizedLegendre (n : ℕ) : LegendreSpace :=
  √(2*(n:ℝ)+1) • polynomialL2 (shifted n)

/-- The normalized shifted Legendre polynomials are orthonormal.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem normalizedLegendre_orthonormal : Orthonormal ℝ normalizedLegendre := by
  rw [orthonormal_iff_ite]
  intro n j
  rw [normalizedLegendre,normalizedLegendre,inner_smul_left,inner_smul_right]
  simp only [starRingEnd_apply, star_trivial]
  rw [polynomialL2_inner]
  split_ifs with h
  · subst j
    change √(2*(n:ℝ)+1)*(√(2*(n:ℝ)+1)*legendreNorm n)=1
    rw [legendre_norm]
    have hn : 0 < 2*(n:ℝ)+1 := by positivity
    rw [← mul_assoc,Real.mul_self_sqrt hn.le]
    field_simp
  · have hz : polynomialIntegral (shifted n*shifted j)=0 := by
      change (∫ x in (0:ℝ)..1, (shifted n*shifted j).eval x)=0
      simpa only [eval_mul, legendreValue] using legendre_orthogonal h
    rw [hz,mul_zero,mul_zero]

/-- The identity `(Submodule.span ℝ (range normalizedLegendre)).topologicalClosure=⊤`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem normalizedLegendre_span_dense :
    (Submodule.span ℝ (range normalizedLegendre)).topologicalClosure=⊤ := by
  let S := Submodule.span ℝ (range normalizedLegendre)
  have hm : ∀ n, polynomialL2 (shifted n) ∈ S := by
    intro n
    have hn : √(2*(n:ℝ)+1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have h := S.smul_mem (√(2*(n:ℝ)+1))⁻¹ (Submodule.subset_span (mem_range_self n))
    simpa only [normalizedLegendre,smul_smul,inv_mul_cancel₀ hn,one_smul] using h
  have hs : ∀ p, polynomialL2 p ∈ S := by
    intro p
    have hp : p ∈ Submodule.span ℝ (range shifted) := by rw [shifted_span]; trivial
    induction hp using Submodule.span_induction with
    | mem p hp => obtain ⟨n,rfl⟩ := hp; exact hm n
    | zero => simpa only [map_zero] using S.zero_mem
    | add p q _ _ hp hq => simpa only [map_add] using S.add_mem hp hq
    | smul c p _ hp => simpa only [map_smul] using S.smul_mem c hp
  apply top_unique
  intro v _
  have hv : v ∈ closure (range polynomialL2) := by rw [polynomialL2_denseRange.closure_range]; trivial
  exact closure_mono (range_subset_iff.mpr hs) hv

/-- A complete Hilbert basis, with exact normalized polynomial representatives in Lebesgue
L². Endpoints are null and have no effect.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
def legendreHilbertBasis : HilbertBasis ℕ ℝ LegendreSpace :=
  HilbertBasis.mk normalizedLegendre_orthonormal (by rw [normalizedLegendre_span_dense])

/-- The identity `legendreHilbertBasis n=normalizedLegendre n`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem legendreHilbertBasis_apply (n : ℕ) : legendreHilbertBasis n=normalizedLegendre n :=
  congrFun (HilbertBasis.coe_mk _ _) n

end
end PersymmetricExtremals.Chains.SineContinuum
