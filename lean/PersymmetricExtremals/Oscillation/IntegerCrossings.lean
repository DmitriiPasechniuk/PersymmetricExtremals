import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace PersymmetricExtremals.Oscillation

open Set Filter
open scoped Topology

private theorem left_sample {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hd : HasDerivAt f d b) (hpos : 0 < d) :
    ∃ x ∈ Ioo a b, f x < f b := by
  have hf := hd.tendsto_slope.mono_left
    (nhdsWithin_mono b (show Iio b ⊆ {b}ᶜ from fun y hy => ne_of_lt hy))
  have h₁ : ∀ᶠ x in 𝓝[<] b, 0 < slope f b x := hf.eventually (Ioi_mem_nhds hpos)
  have h₂ : ∀ᶠ x in 𝓝[<] b, a < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab)
  have h₃ : ∀ᶠ x in 𝓝[<] b, x < b := self_mem_nhdsWithin
  obtain ⟨x, hx, ha, hb⟩ := (h₁.and (h₂.and h₃)).exists
  rw [slope_comm] at hx
  exact ⟨x, ⟨ha, hb⟩, (slope_pos_iff_of_le hb.le).mp hx⟩

private theorem right_sample {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hd : HasDerivAt f d a) (hpos : 0 < d) :
    ∃ x ∈ Ioo a b, f a < f x := by
  have hf := hd.tendsto_slope.mono_left
    (nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun y hy => ne_of_gt hy))
  have h₁ : ∀ᶠ x in 𝓝[>] a, 0 < slope f a x := hf.eventually (Ioi_mem_nhds hpos)
  have h₂ : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  have h₃ : ∀ᶠ x in 𝓝[>] a, x < b := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hab)
  obtain ⟨x, hx, ha, hb⟩ := (h₁.and (h₂.and h₃)).exists
  exact ⟨x, ⟨ha, hb⟩, (slope_pos_iff_of_le ha.le).mp hx⟩

private theorem crosses_level {f : ℝ → ℝ} {a b r : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ha : f a < r) (hb : r < f b) :
    ∃ x ∈ Ioo a b, f x = r := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf ⟨ha.le, hb.le⟩
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 (fun he => ?_), lt_of_le_of_ne hx.2 (fun he => ?_)⟩, hfx⟩
  · subst a
    exact ha.ne hfx
  · subst b
    exact hb.ne hfx.symm

/-- A continuous phase starting at `-1/2` hits integer zero at its first ascending
integer crossing. Its derivative away from the integer levels can have either sign. -/
theorem first_integer_crossing {f : ℝ → ℝ} {a b d : ℝ} {k : ℤ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (ha : f a = -1/2) (hb : f b = k) (hd : HasDerivAt f d b) (hpos : 0 < d)
    (hfree : ∀ x ∈ Ioo a b, ∀ z : ℤ, f x ≠ z) :
    k = 0 := by
  by_contra hk
  rcases lt_or_gt_of_ne hk with hlo | hhi
  · obtain ⟨z, hz, hzval⟩ := left_sample hab hd hpos
    have hk₁ : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hsub : Icc a z ⊆ Icc a b := Icc_subset_Icc le_rfl hz.2.le
    obtain ⟨t, ht, htval⟩ := crosses_level (f := fun x => -f x) (r := 1) hz.1.le
      ((hf.mono hsub).neg) (by linarith) (by linarith)
    exact hfree t ⟨ht.1, ht.2.trans hz.2⟩ (-1) (by push_cast; linarith)
  · have hk₁ : 0 < (k : ℝ) := by exact_mod_cast hhi
    obtain ⟨x, hx, hfx⟩ := crosses_level (r := 0) hab.le hf (by linarith) (by linarith)
    exact hfree x hx 0 (by simpa using hfx)

/-- Two consecutive ascending integer crossings are one unit apart. -/
theorem next_integer_crossing {f : ℝ → ℝ} {a b da db : ℝ} {k l : ℤ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (ha : f a = k) (hb : f b = l)
    (hda : HasDerivAt f da a) (hdb : HasDerivAt f db b) (hpa : 0 < da) (hpb : 0 < db)
    (hfree : ∀ x ∈ Ioo a b, ∀ z : ℤ, f x ≠ z) :
    l = k+1 := by
  have hl : k < l := by
    by_contra! hkl
    let m := (a+b)/2
    have hm₁ : a < m := by dsimp [m]; linarith
    have hm₂ : m < b := by dsimp [m]; linarith
    obtain ⟨x, hx, hfx⟩ := right_sample hm₁ hda hpa
    obtain ⟨y, hy, hfy⟩ := left_sample hm₂ hdb hpb
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1.le hy.2.le
    have hkl' : (l : ℝ) ≤ k := by exact_mod_cast hkl
    obtain ⟨z, hz, hzval⟩ := crosses_level (f := fun t => -f t) (r := -(k : ℝ))
      (hx.2.trans hy.1).le ((hf.mono hsub).neg) (by linarith) (by linarith)
    exact hfree z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩ k (by linarith)
  by_contra h
  have hk₁ : ((k+1 : ℤ) : ℝ) < l := by exact_mod_cast (show k+1 < l by omega)
  obtain ⟨x, hx, hfx⟩ := crosses_level (r := ((k+1 : ℤ) : ℝ)) hab.le hf
    (by rw [ha]; push_cast; linarith) (by rwa [hb])
  exact hfree x hx (k+1) hfx

end PersymmetricExtremals.Oscillation
