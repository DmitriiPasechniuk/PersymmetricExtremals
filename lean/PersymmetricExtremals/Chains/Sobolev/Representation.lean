import PersymmetricExtremals.Chains.Sobolev.Energy

/-! Exact energy of the continuous representative, with its AE derivative.
Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.Sobolev
noncomputable section
open PersymmetricExtremals.Chains.Continuum Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
set_option backward.isDefEq.respectTransparency false

/-- The limit `Tendsto f atTop (𝓝 0) ∧
Tendsto f atBot (𝓝 0)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem SobolevRegular.tendsto_zero {f d : ℝ → ℝ} (h : SobolevRegular f d) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) := by
  have aux {l : Filter ℝ} (ht : Tendsto (fun x => f x^2) l (𝓝 0)) :
      Tendsto f l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, sqrt_sq_eq_abs, Real.norm_eq_abs, sqrt_zero] using
      (continuous_sqrt.tendsto 0).comp ht
  exact ⟨aux h.square_tendsto_zero.1, aux h.square_tendsto_zero.2⟩

/-- The bound `SobolevRegular (fun x => f x-g x) (fun x => d x-e x) where
value_memLp`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem SobolevRegular.sub {f d g e : ℝ → ℝ}
    (hf : SobolevRegular f d) (hg : SobolevRegular g e) :
    SobolevRegular (fun x => f x-g x) (fun x => d x-e x) where
  value_memLp := hf.value_memLp.sub hg.value_memLp
  derivative_memLp := hf.derivative_memLp.sub hg.derivative_memLp
  locally_ac a b := by
    apply ((hf.locally_ac a b).sub (hg.locally_ac a b)).congr
    intro x _
    rfl
  derivative_ae := by
    filter_upwards [hf.derivative_ae, hg.derivative_ae] with x hx hy
    exact hx.sub hy

/-- The homogeneous first-order equation has no nonzero H1 solution.

The identity `f=0`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem SobolevRegular.eq_zero_of_derivative_add {f d : ℝ → ℝ}
    (h : SobolevRegular f d) (hz : ∀ᵐ x, d x+f x=0) : f=0 := by
  have hac (a b : ℝ) : AbsolutelyContinuousOnInterval (fun x => exp x*f x) a b := by
    have he : AbsolutelyContinuousOnInterval exp a b :=
      (contDiff_exp.contDiffOn : ContDiffOn ℝ 1 exp (uIcc a b)).absolutelyContinuousOnInterval
    apply (he.mul (h.locally_ac a b)).congr
    intro x _
    rfl
  have hder : ∀ᵐ x, HasDerivAt (fun x => exp x*f x) 0 x := by
    filter_upwards [h.derivative_ae, hz] with x hx hxz
    convert (hasDerivAt_exp x).mul hx using 1
    linear_combination -(exp x)*hxz
  have he (x : ℝ) : exp x*f x=f 0 := by
    obtain ⟨c,hc⟩ := (hac 0 x).const_of_ae_hasDerivAt_zero
      (hder.mono (fun _ hx _ => hx))
    have h0 := hc 0 left_mem_uIcc
    have hx := hc x right_mem_uIcc
    simpa only [exp_zero, one_mul] using hx.trans h0.symm
  have ht : Tendsto (fun x => exp x*f x) atBot (𝓝 0) := by
    simpa only [mul_zero] using tendsto_exp_atBot.mul h.tendsto_zero.2
  have hf0 : f 0=0 := tendsto_nhds_unique
    (by simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => f 0) atBot (𝓝 (f 0)))) ht
  funext x
  have hx : exp x*f x=0 := (he x).trans hf0
  exact (mul_eq_zero.mp hx).resolve_left (exp_ne_zero x)

/-- Every H1 representative is the causal representative of f'+f.

Existence: `∃ g : FeatureSpace, f=causalValue g ∧ g
=ᵐ[volume] (fun x => d x+f x)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem SobolevRegular.causal_representation {f d : ℝ → ℝ}
    (h : SobolevRegular f d) :
    ∃ g : FeatureSpace, f=causalValue g ∧
      g =ᵐ[volume] (fun x => d x+f x) := by
  have hm : MemLp (fun x => d x+f x) 2 volume := h.derivative_memLp.add h.value_memLp
  let g : FeatureSpace := hm.toLp (fun x => d x+f x)
  have hg : g =ᵐ[volume] (fun x => d x+f x) := hm.coeFn_toLp
  refine ⟨g, ?_, hg⟩
  have hr := h.sub (causalValue_sobolev g)
  have hz : ∀ᵐ x, (d x-(g x-causalValue g x))+(f x-causalValue g x)=0 := by
    filter_upwards [hg] with x hx
    rw [hx]
    ring
  have he := hr.eq_zero_of_derivative_add hz
  funext x
  have hx := congr_fun he x
  change f x-causalValue g x=0 at hx
  exact sub_eq_zero.mp hx

end
end PersymmetricExtremals.Chains.Sobolev
