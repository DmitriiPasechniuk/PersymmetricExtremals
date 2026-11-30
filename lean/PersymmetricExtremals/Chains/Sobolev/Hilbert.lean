import PersymmetricExtremals.Chains.Sobolev.Representation
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The article's k_x=e^{-|·-x|}/2, in exact H1 coordinates.
Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.Sobolev
noncomputable section
open PersymmetricExtremals.Chains.Continuum Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
set_option backward.isDefEq.respectTransparency false

/-- H1 in integrating-factor coordinates. `H1.rep` is the unique continuous Sobolev representative;
`H1.range_iff` proves that these coordinates cover the H1 space, and `H1.inner_energy`
identifies its integral inner product.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
abbrev H1 := FeatureSpace

namespace H1

/-- The continuous representative of an element of H1.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
def rep (u : H1) : ℝ → ℝ := causalValue u
/-- The almost everywhere derivative of the representative: `u - rep u`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
def slope (u : H1) : ℝ → ℝ := fun x => u x-rep u x

/-- The representative and its slope satisfy the one-dimensional Sobolev conditions.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem regular (u : H1) : SobolevRegular (rep u) (slope u) := causalValue_sobolev u
/-- Continuity: `Continuous (rep u)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem continuous_rep (u : H1) : Continuous (rep u) := causalValue_continuous u

/-- The equivalence `(∃ u : H1, rep u=f) ↔ ∃ d, SobolevRegular f d`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem range_iff (f : ℝ → ℝ) :
    (∃ u : H1, rep u=f) ↔ ∃ d, SobolevRegular f d := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨slope u, regular u⟩
  · rintro ⟨d,hd⟩
    obtain ⟨u,hu,_⟩ := hd.causal_representation
    exact ⟨u,hu.symm⟩

/-- The identity `rep (0 : H1)=0`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem rep_zero : rep (0 : H1)=0 := by
  funext x
  simp [rep, causalValue]

/-- The continuous representative determines the element of H1.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem rep_injective : Function.Injective rep := by
  intro u v huv
  have ha : ∀ᵐ x, HasDerivAt (rep u) (u x-rep u x) x := (regular u).derivative_ae
  have hb : ∀ᵐ x, HasDerivAt (rep u) (v x-rep u x) x := by
    simpa only [slope, ← huv] using (regular v).derivative_ae
  apply Lp.ext
  filter_upwards [ha,hb] with x hx hy
  have he := hx.unique hy
  linarith

/-- Integrability: `Integrable (fun x => slope u x*rep v x+rep u x*slope
v x)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem product_derivative_integrable (u v : H1) :
    Integrable (fun x => slope u x*rep v x+rep u x*slope v x) :=
  (l2_product_integrable (regular u).derivative_memLp (regular v).value_memLp).add
    (l2_product_integrable (regular u).value_memLp (regular v).derivative_memLp)

/-- The identity `(∫ x, slope u x*rep v x+rep u x*slope v x)=0`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem integral_product_derivative_zero (u v : H1) :
    (∫ x, slope u x*rep v x+rep u x*slope v x)=0 := by
  -- Use the fundamental theorem of calculus with its explicit integrability and
  -- endpoint hypotheses.
  apply locallyAC_integral_derivative_zero
    (l2_product_integrable (regular u).value_memLp (regular v).value_memLp)
    (product_derivative_integrable u v)
  · intro a b
    apply (((regular u).locally_ac a b).mul ((regular v).locally_ac a b)).congr
    intro x _
    rfl
  · filter_upwards [(regular u).derivative_ae,(regular v).derivative_ae] with x hx hy
    exact hx.mul hy

/-- The identity `inner ℝ u v=(∫ x, slope u x*slope v x)+(∫ x, rep u x*rep v x)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem inner_energy (u v : H1) :
    inner ℝ u v=(∫ x, slope u x*slope v x)+(∫ x, rep u x*rep v x) := by
  rw [L2.inner_def]
  have he (x : ℝ) : inner ℝ (u x) (v x) =
      (slope u x*slope v x+rep u x*rep v x)+
        (slope u x*rep v x+rep u x*slope v x) := by
    simp only [RCLike.inner_apply, conj_trivial, slope]
    ring
  -- Establish hi as the integrability justification for the later integral estimates or
  -- changes of order.
  have hi : Integrable (fun x => slope u x*slope v x+rep u x*rep v x) :=
    (l2_product_integrable (regular u).derivative_memLp (regular v).derivative_memLp).add
      (l2_product_integrable (regular u).value_memLp (regular v).value_memLp)
  simp_rw [he]
  rw [integral_add hi (product_derivative_integrable u v),
    integral_product_derivative_zero, add_zero,
    integral_add (l2_product_integrable (regular u).derivative_memLp (regular v).derivative_memLp)
      (l2_product_integrable (regular u).value_memLp (regular v).value_memLp)]

end H1
end
end PersymmetricExtremals.Chains.Sobolev
