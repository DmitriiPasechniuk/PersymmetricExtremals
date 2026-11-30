import PersymmetricExtremals.Chains.Sobolev.CausalRegularity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The boundary terms vanish, so the integrating factor preserves the exact H1 energy.
Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.Sobolev
noncomputable section
open PersymmetricExtremals.Chains.Continuum Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
set_option backward.isDefEq.respectTransparency false

/-- The one-dimensional Sobolev conditions, with a locally absolutely continuous
representative and its almost everywhere derivative.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
structure SobolevRegular (f d : ℝ → ℝ) : Prop where
  /-- The function belongs to L². -/
  value_memLp : MemLp f 2 volume
  /-- Its proposed weak/almost-everywhere derivative belongs to L². -/
  derivative_memLp : MemLp d 2 volume
  /-- Local absolute continuity identifies the derivative of the canonical representative. -/
  locally_ac : ∀ a b, AbsolutelyContinuousOnInterval f a b
  /-- The declared derivative agrees with the derivative almost everywhere. -/
  derivative_ae : ∀ᵐ x, HasDerivAt f (d x) x

/-- Integrability: `Integrable (fun x => f x*g x)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem l2_product_integrable {f g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) : Integrable (fun x => f x*g x) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

/-- FTC for a locally absolutely continuous representative and its AE derivative.

The identity `(∫ x in a..b, d x) = f b-f a`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem locallyAC_integral_eq_sub {f d : ℝ → ℝ}
    (hac : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x, HasDerivAt f (d x) x) (a b : ℝ) :
    (∫ x in a..b, d x) = f b-f a := by
  -- Use the fundamental theorem of calculus with its explicit integrability and
  -- endpoint hypotheses.
  rw [← (hac a b).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hd] with x hx
  exact fun _ => hx.deriv.symm

/-- Integrable locally AC functions with an integrable AE derivative vanish at both ends.

The limit `Tendsto f atTop (𝓝 0) ∧
Tendsto f atBot (𝓝 0)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem locallyAC_tendsto_zero {f d : ℝ → ℝ}
    (hf : Integrable f) (hd : Integrable d)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hder : ∀ᵐ x, HasDerivAt f (d x) x) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) := by
  have he (x : ℝ) : f x = f 0+∫ t in (0:ℝ)..x, d t := by
    rw [locallyAC_integral_eq_sub hac hder]
    ring
  have ht : Tendsto f atTop (𝓝 (f 0+∫ t in Ioi (0:ℝ), d t)) := by
    simpa only [id_eq, ← he] using
      (intervalIntegral_tendsto_integral_Ioi 0 hd.integrableOn tendsto_id).const_add (f 0)
  have hb : Tendsto f atBot (𝓝 (f 0-∫ t in Iic (0:ℝ), d t)) := by
    have he' (x : ℝ) : f 0-(∫ t in x..(0:ℝ), d t) = f x := by
      rw [locallyAC_integral_eq_sub hac hder]
      ring
    simpa only [id_eq, he'] using
      (intervalIntegral_tendsto_integral_Iic 0 hd.integrableOn tendsto_id).const_sub (f 0)
  have htz : f 0+(∫ t in Ioi (0:ℝ), d t) = 0 := by
    apply IntegrableAtFilter.eq_zero_of_tendsto (μ := volume)
      ⟨univ, univ_mem, by simpa using hf⟩ ?_ ht
    intro s hs
    obtain ⟨b, hb⟩ := mem_atTop_sets.mp hs
    rw [← top_le_iff, ← volume_Ici (a := b)]
    exact measure_mono hb
  have hbz : f 0-(∫ t in Iic (0:ℝ), d t) = 0 := by
    apply IntegrableAtFilter.eq_zero_of_tendsto (μ := volume)
      ⟨univ, univ_mem, by simpa using hf⟩ ?_ hb
    intro s hs
    obtain ⟨b, hb⟩ := mem_atBot_sets.mp hs
    apply le_antisymm le_top
    rw [← volume_Iic (a := b)]
    exact measure_mono hb
  exact ⟨htz ▸ ht, hbz ▸ hb⟩

/-- The identity `(∫ x, d x) = 0`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem locallyAC_integral_derivative_zero {f d : ℝ → ℝ}
    (hf : Integrable f) (hd : Integrable d)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hder : ∀ᵐ x, HasDerivAt f (d x) x) : (∫ x, d x) = 0 := by
  have hz := locallyAC_tendsto_zero hf hd hac hder
  have ht := intervalIntegral_tendsto_integral_Ioi 0 hd.integrableOn tendsto_id
  have hb := intervalIntegral_tendsto_integral_Iic 0 hd.integrableOn tendsto_id
  have et : (∫ t in Ioi (0:ℝ), d t) = -f 0 := by
    have h : Tendsto (fun x => ∫ t in (0:ℝ)..x, d t) atTop (𝓝 (0-f 0)) := by
      simpa only [locallyAC_integral_eq_sub hac hder] using hz.1.sub_const (f 0)
    simpa using tendsto_nhds_unique ht h
  have eb : (∫ t in Iic (0:ℝ), d t) = f 0 := by
    have h : Tendsto (fun x => ∫ t in x..(0:ℝ), d t) atBot (𝓝 (f 0-0)) := by
      simpa only [locallyAC_integral_eq_sub hac hder] using hz.2.const_sub (f 0)
    simpa using tendsto_nhds_unique hb h
  rw [← intervalIntegral.integral_Iic_add_Ioi hd.integrableOn hd.integrableOn (b := 0), et, eb]
  ring

/-- Absolute continuity on an interval: `AbsolutelyContinuousOnInterval (fun x => f x^2)
a b`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem SobolevRegular.square_locallyAC {f d : ℝ → ℝ} (h : SobolevRegular f d) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => f x^2) a b := by
  apply ((h.locally_ac a b).mul (h.locally_ac a b)).congr
  intro x _
  change f x*f x = f x^2
  ring

/-- The eventual or almost-everywhere property `∀ᵐ x, HasDerivAt (fun x => f
x^2) (2*(f x*d x)) x`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem SobolevRegular.square_derivative_ae {f d : ℝ → ℝ} (h : SobolevRegular f d) :
    ∀ᵐ x, HasDerivAt (fun x => f x^2) (2*(f x*d x)) x := by
  filter_upwards [h.derivative_ae] with x hx
  convert hx.pow 2 using 1
  simp [mul_assoc]

/-- The limit `Tendsto (fun x => f x^2)
atTop (𝓝 0) ∧ Tendsto (fun x => f x^2) atBot (𝓝 0)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem SobolevRegular.square_tendsto_zero {f d : ℝ → ℝ} (h : SobolevRegular f d) :
    Tendsto (fun x => f x^2) atTop (𝓝 0) ∧ Tendsto (fun x => f x^2) atBot (𝓝 0) :=
  locallyAC_tendsto_zero h.value_memLp.integrable_sq
    ((l2_product_integrable h.value_memLp h.derivative_memLp).const_mul 2)
    h.square_locallyAC h.square_derivative_ae

/-- The bound `SobolevRegular (causalValue g) (fun x => g x-causalValue g x)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalValue_sobolev (g : FeatureSpace) :
    SobolevRegular (causalValue g) (fun x => g x-causalValue g x) :=
  ⟨causalValue_memLp g, (Lp.memLp g).sub (causalValue_memLp g),
    causalValue_absolutelyContinuous g, causalValue_hasDerivAt_ae g⟩

end
end PersymmetricExtremals.Chains.Sobolev
