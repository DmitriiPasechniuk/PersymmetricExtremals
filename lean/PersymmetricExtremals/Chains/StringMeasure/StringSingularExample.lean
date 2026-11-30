import PersymmetricExtremals.Chains.Continuum.SingularExampleDensity
import PersymmetricExtremals.Chains.StringMeasure.StringQuantileAtoms
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

noncomputable section

local notation "𝔪" => singularExampleDensity
local notation "𝔥m" => singularExampleDensity_mass_pos
local notation "𝔥c" => singularExampleDensity_compactSupport
local notation "μₑ" => stringMeasure 𝔪 𝔥m 𝔥c
local notation "ρₑ" => stringDensity 𝔪 𝔥m 𝔥c
local notation "Pₑ" => (cdf (stringMeasure 𝔪 𝔥m 𝔥c) : ℝ → ℝ)
local notation "eₑ" => coordinateIso 𝔪 𝔥m 𝔥c
local notation "θₑ" => stringTheta 𝔪 𝔥m 𝔥c

private theorem example_density_at (x : ℝ) :
    ρₑ (eₑ x) = singularExampleDensity.value x * groundProduct 𝔪 𝔥m x^2 / varpi 𝔪 𝔥m :=
  stringDensity_at_coordinate 𝔪 𝔥m 𝔥c x

private theorem example_density_pos_iff (x : ℝ) :
    0 < ρₑ (eₑ x) ↔ x ∈ singularExampleOpen ∩ Ioo 0 1 := by
  rw [example_density_at, div_pos_iff_of_pos_right (varpi_pos 𝔪 𝔥m 𝔥c),
    mul_pos_iff_of_pos_right (pow_pos (groundProduct_pos 𝔪 𝔥m 𝔥c x) 2),
    singularExampleDensity_pos_iff]

private theorem example_density_zero {x : ℝ} (hx : x ∉ singularExampleOpen ∩ Ioo 0 1) :
    ρₑ (eₑ x) = 0 :=
  le_antisymm (not_lt.mp fun h => hx ((example_density_pos_iff x).mp h))
    (stringDensity_nonneg 𝔪 𝔥m 𝔥c _)

private theorem example_interval_mass {c d : ℝ} (hcd : c < d) (h : Ioo c d ⊆ Ioo 0 1) :
    0 < μₑ (Ioo (eₑ c) (eₑ d)) := by
  obtain ⟨a, b, hab, hsub⟩ := singularExampleOpen_interval hcd
  have hcd' := (Ioo_subset_Ioo_iff hab).mp (hsub.trans inter_subset_right)
  have hpos : ∀ y ∈ Ioo (eₑ a) (eₑ b), 0 < ρₑ y := by
    intro y hy
    obtain ⟨x, rfl⟩ := (eₑ).surjective y
    rw [example_density_pos_iff]
    have hx : x ∈ Ioo a b := ⟨(eₑ).lt_iff_lt.mp hy.1, (eₑ).lt_iff_lt.mp hy.2⟩
    exact ⟨(hsub hx).1, h (hsub hx).2⟩
  refine (stringMeasure_pos_of_density_pos 𝔪 𝔥m 𝔥c ((eₑ).lt_iff_lt.mpr hab) hpos).trans_le
    (measure_mono (Ioo_subset_Ioo ((eₑ).monotone hcd'.1) ((eₑ).monotone hcd'.2)))

private theorem example_cdf_zero : Pₑ (eₑ 0) = 0 := by
  have h : μₑ (Iic (eₑ 0)) = 0 := by
    refine stringMeasure_null_of_density_zero 𝔪 𝔥m 𝔥c measurableSet_Iic fun y hy => ?_
    obtain ⟨x, rfl⟩ := (eₑ).surjective y
    exact example_density_zero fun hx => absurd ((eₑ).le_iff_le.mp hy) (not_le.mpr hx.2.1)
  rw [cdf_eq_real, measureReal_def, h, ENNReal.toReal_zero]

private theorem example_cdf_one : Pₑ (eₑ 1) = 1 := by
  have h : μₑ (Ioi (eₑ 1)) = 0 := by
    refine stringMeasure_null_of_density_zero 𝔪 𝔥m 𝔥c measurableSet_Ioi fun y hy => ?_
    obtain ⟨x, rfl⟩ := (eₑ).surjective y
    exact example_density_zero fun hx => absurd ((eₑ).lt_iff_lt.mp hy) (not_lt.mpr hx.2.2.le)
  have h1 : μₑ (Iic (eₑ 1)) = 1 := by
    rw [← prob_compl_eq_zero_iff measurableSet_Iic, compl_Iic]; exact h
  rw [cdf_eq_real, measureReal_def, h1, ENNReal.toReal_one]

private theorem example_cdf_interior {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    Pₑ (eₑ k) ∈ Ioo (0:ℝ) 1 := by
  constructor
  · have h := example_interval_mass (c := 0) (d := k) hk.1 (Ioo_subset_Ioo_right hk.2.le)
    have h2 := (h.trans_le (measure_mono Ioo_subset_Ioc_self))
    rw [stringMeasure_Ioc, example_cdf_zero, sub_zero] at h2
    exact ENNReal.ofReal_pos.mp h2
  · have h := example_interval_mass (c := k) (d := 1) hk.2 (Ioo_subset_Ioo_left hk.1.le)
    have h2 := (h.trans_le (measure_mono Ioo_subset_Ioc_self))
    rw [stringMeasure_Ioc, example_cdf_one] at h2
    linarith only [ENNReal.ofReal_pos.mp h2]

/-- The example has no atoms. -/
theorem singularExample_no_atoms (p : ℝ) : θₑ {p} = 0 := by
  by_contra hne
  have hp : 0 < θₑ {p} := pos_iff_ne_zero.mpr hne
  let q : UnitPoint := ⟨p, stringTheta_atom_mem 𝔪 𝔥m 𝔥c hp⟩
  obtain ⟨hlt, hgap, _, _⟩ := stringQuantile_atom_gap 𝔪 𝔥m 𝔥c q hp
  obtain ⟨hle, hF, _⟩ := stringQuantileRight_properties 𝔪 𝔥m 𝔥c q
  set l := stringQuantile 𝔪 𝔥m 𝔥c q
  set r := stringQuantileRight 𝔪 𝔥m 𝔥c q
  have hPl : Pₑ l = q := cdf_quantile q.property
  have hPr : Pₑ r = q := by
    have h : r ∈ Pₑ ⁻¹' {(q:ℝ)} := by rw [hF]; exact ⟨hle, le_rfl⟩
    exact h
  set a := (eₑ).symm l
  set b := (eₑ).symm r
  have hal : eₑ a = l := (eₑ).apply_symm_apply l
  have hbr : eₑ b = r := (eₑ).apply_symm_apply r
  have hab : a < b := (eₑ).symm.lt_iff_lt.mpr hlt
  have ha1 : a < 1 := by
    by_contra h
    have h1 := monotone_cdf μₑ ((eₑ).monotone (not_lt.mp h))
    rw [hal, example_cdf_one, hPl] at h1
    exact absurd q.property.2 (not_lt.mpr h1)
  have hb0 : 0 < b := by
    by_contra h
    have h1 := monotone_cdf μₑ ((eₑ).monotone (not_lt.mp h))
    rw [hbr, example_cdf_zero, hPr] at h1
    exact absurd q.property.1 (not_lt.mpr h1)
  have hcd : max a 0 < min b 1 := max_lt (lt_min hab ha1) (lt_min hb0 one_pos)
  have hpos := example_interval_mass hcd
    (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _))
  have hsub : Ioo (eₑ (max a 0)) (eₑ (min b 1)) ⊆ Ioo l r := by
    refine Ioo_subset_Ioo ?_ ?_
    · rw [← hal]; exact (eₑ).monotone (le_max_left _ _)
    · rw [← hbr]; exact (eₑ).monotone (min_le_left _ _)
  exact hpos.ne' (measure_mono_null hsub hgap)

private theorem example_symm_differentiable : Differentiable ℝ (eₑ).symm := by
  intro y
  have hx := coordinate_hasDerivAt 𝔪 𝔥m 𝔥c ((eₑ).symm y)
  have hU := (groundProduct_pos 𝔪 𝔥m 𝔥c ((eₑ).symm y)).ne'
  refine (HasDerivAt.of_local_left_inverse (eₑ).symm.continuous.continuousAt hx (inv_ne_zero hU)
    (Eventually.of_forall fun z => ?_)).differentiableAt
  exact (eₑ).apply_symm_apply z

/-- A Lebesgue-null set carrying positive θ-mass, and the absence of atoms. -/
theorem singularExample_null_set :
    ∃ N : Set ℝ, MeasurableSet N ∧ volume N = 0 ∧ 0 < θₑ N := by
  have : IsProbabilityMeasure θₑ := stringTheta_probability 𝔪 𝔥m 𝔥c
  set K := Icc (0:ℝ) 1 \ singularExampleOpen
  have hKc : IsCompact K := isCompact_Icc.diff singularExampleOpen_isOpen
  set S := eₑ '' K
  have hSc : IsCompact S := hKc.image (eₑ).continuous
  have hS0 : μₑ S = 0 := by
    refine stringMeasure_null_of_density_zero 𝔪 𝔥m 𝔥c hSc.measurableSet fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := hy
    exact example_density_zero fun h => hx.2 h.1
  set N := Pₑ '' S
  have hNc : IsCompact N := hSc.image cdf_continuous
  have hP : Measurable Pₑ := cdf_continuous.measurable
  refine ⟨N, hNc.measurableSet, ?_, ?_⟩
  · -- the interior part of `N` pulls back into `S`
    have hpre : Pₑ ⁻¹' (N ∩ Ioo 0 1) ⊆ S := by
      rintro y ⟨⟨s, hs, hys⟩, hv⟩
      let v : UnitPoint := ⟨Pₑ y, hv⟩
      obtain ⟨hle, hF, hAtom⟩ := stringQuantileRight_properties 𝔪 𝔥m 𝔥c v
      have heq : stringQuantile 𝔪 𝔥m 𝔥c v = stringQuantileRight 𝔪 𝔥m 𝔥c v := by
        refine le_antisymm hle (not_lt.mp fun h => ?_)
        have := hAtom.mpr h
        rw [measureReal_def, singularExample_no_atoms, ENNReal.toReal_zero] at this
        exact lt_irrefl 0 this
      have h1 : y ∈ Pₑ ⁻¹' {(v:ℝ)} := rfl
      have h2 : s ∈ Pₑ ⁻¹' {(v:ℝ)} := hys
      rw [hF, heq] at h1 h2
      have : y = s := by linarith only [h1.1, h1.2, h2.1, h2.2]
      rw [this]; exact hs
    have hI : volume (N ∩ Ioo 0 1) = 0 := by
      have h1 : unitMeasure (N ∩ Ioo 0 1) = 0 := by
        rw [← (stringQuantile_cdf_pushforwards 𝔪 𝔥m 𝔥c).2,
          Measure.map_apply hP (hNc.measurableSet.inter measurableSet_Ioo)]
        exact measure_mono_null hpre hS0
      rw [unitMeasure, Measure.restrict_apply (hNc.measurableSet.inter measurableSet_Ioo),
        inter_assoc, inter_self] at h1
      exact h1
    have hsub : N ⊆ (N ∩ Ioo 0 1) ∪ ({0} ∪ {1}) := by
      rintro v ⟨y, _, rfl⟩
      by_cases h : Pₑ y ∈ Ioo (0:ℝ) 1
      · exact Or.inl ⟨⟨y, by assumption, rfl⟩, h⟩
      · right
        have h₀ := cdf_nonneg μₑ y
        have h₁ := cdf_le_one μₑ y
        rcases h₀.eq_or_lt with h0 | h0
        · exact Or.inl h0.symm
        · exact Or.inr (le_antisymm h₁ (le_of_not_gt fun h' => h ⟨h0, h'⟩))
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff, measure_union_null_iff]
    exact ⟨hI, measure_singleton 0, measure_singleton 1⟩
  · -- positive quantile mass from the positive length of the complement
    have hKI : 0 < volume (K ∩ Ioo 0 1) := by
      have hK := singularExampleComplement_volume
      have hsub : K ⊆ (K ∩ Ioo 0 1) ∪ ({0} ∪ {1}) := by
        intro x hx
        by_cases h : x ∈ Ioo (0:ℝ) 1
        · exact Or.inl ⟨hx, h⟩
        · right
          rcases hx.1.1.eq_or_lt with h0 | h0
          · exact Or.inl h0.symm
          · exact Or.inr (le_antisymm hx.1.2 (le_of_not_gt fun h' => h ⟨h0, h'⟩))
      refine pos_iff_ne_zero.mpr fun h0 => hK.ne' (measure_mono_null hsub ?_)
      rw [measure_union_null_iff, measure_union_null_iff]
      exact ⟨h0, measure_singleton 0, measure_singleton 1⟩
    have hImg : 0 < volume (eₑ '' (K ∩ Ioo 0 1)) := by
      refine pos_iff_ne_zero.mpr fun h0 => hKI.ne' ?_
      have h := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
        example_symm_differentiable.differentiableOn h0
      rwa [(eₑ).symm_image_image] at h
    have hQ : 0 < quantileMeasure μₑ N := by
      unfold quantileMeasure
      rw [Measure.restrict_apply hNc.measurableSet,
        Measure.map_apply hP (hNc.measurableSet.inter measurableSet_Ioo)]
      refine hImg.trans_le (measure_mono ?_)
      rintro y ⟨x, hx, rfl⟩
      exact ⟨⟨eₑ x, ⟨x, hx.1, rfl⟩, rfl⟩, example_cdf_interior hx.2⟩
    have hac : quantileMeasure μₑ ≪ θₑ := by
      rw [stringQuantile_measure_from_theta 𝔪 𝔥m 𝔥c]
      exact (withDensity_absolutelyContinuous _ _).smul_left _
    exact pos_iff_ne_zero.mpr fun h0 => hQ.ne' (hac h0)

/-- The string measure θ of the example has no atoms and a nonzero singular part with
respect to Lebesgue measure; the singular part has no atoms. -/
theorem singularExample_theta :
    (∀ p : ℝ, θₑ {p} = 0) ∧ (stringTheta 𝔪 𝔥m 𝔥c).singularPart volume ≠ 0 ∧
      (∀ p : ℝ, (stringTheta 𝔪 𝔥m 𝔥c).singularPart volume {p} = 0) ∧
      ∃ N : Set ℝ, MeasurableSet N ∧ volume N = 0 ∧ 0 < θₑ N := by
  have : IsProbabilityMeasure θₑ := stringTheta_probability 𝔪 𝔥m 𝔥c
  obtain ⟨N, hN, hN0, hθN⟩ := singularExample_null_set
  refine ⟨singularExample_no_atoms, fun h => ?_, fun p => ?_, N, hN, hN0, hθN⟩
  · rw [Measure.singularPart_eq_zero] at h
    exact hθN.ne' (h hN0)
  · exact le_antisymm ((Measure.le_iff'.1 (Measure.singularPart_le θₑ volume) {p}).trans_eq
      (singularExample_no_atoms p)) zero_le

end
end PersymmetricExtremals.Chains.StringMeasure
