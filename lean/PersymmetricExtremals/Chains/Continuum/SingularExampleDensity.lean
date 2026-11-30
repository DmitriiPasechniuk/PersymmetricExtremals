import PersymmetricExtremals.Chains.Continuum.PackingDensity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Encodable

namespace PersymmetricExtremals.Chains.Continuum

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Radii summing to one quarter over an enumeration of the rationals. -/
def singularExampleRadius (q : ℚ) : ℝ := (1/8) * (1/2) ^ (Encodable.encode q)

theorem singularExampleRadius_pos (q : ℚ) : 0 < singularExampleRadius q := by
  unfold singularExampleRadius; positivity

/-- An open set containing every rational, of Lebesgue measure at most one half. -/
def singularExampleOpen : Set ℝ :=
  ⋃ q : ℚ, Ioo ((q:ℝ) - singularExampleRadius q) (q + singularExampleRadius q)

theorem singularExampleOpen_isOpen : IsOpen singularExampleOpen :=
  isOpen_iUnion fun _ => isOpen_Ioo

theorem rat_mem_singularExampleOpen (q : ℚ) : (q:ℝ) ∈ singularExampleOpen :=
  mem_iUnion.mpr ⟨q, by
    have := singularExampleRadius_pos q
    exact ⟨by linarith, by linarith⟩⟩

theorem singularExampleOpen_volume : volume singularExampleOpen ≤ ENNReal.ofReal (1/2) := by
  let g : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((1/4) * (1/2:ℝ) ^ n)
  calc volume singularExampleOpen
      ≤ ∑' q : ℚ, volume (Ioo ((q:ℝ) - singularExampleRadius q) (q + singularExampleRadius q)) :=
        measure_iUnion_le _
    _ = ∑' q : ℚ, g (Encodable.encode q) := by
        congr 1; funext q
        rw [Real.volume_Ioo]
        congr 1
        unfold singularExampleRadius; ring
    _ ≤ ∑' n : ℕ, g n := ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective g
    _ = ENNReal.ofReal (∑' n : ℕ, (1/4) * (1/2:ℝ) ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          ((summable_geometric_two).mul_left _)).symm
    _ = ENNReal.ofReal (1/2) := by
        rw [tsum_mul_left, tsum_geometric_two]; norm_num

/-- Every open interval of positive length meets the open set in an open interval. -/
theorem singularExampleOpen_interval {c d : ℝ} (hcd : c < d) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ singularExampleOpen ∩ Ioo c d := by
  obtain ⟨q, hcq, hqd⟩ := exists_rat_btwn hcd
  have hO : IsOpen (singularExampleOpen ∩ Ioo c d) := singularExampleOpen_isOpen.inter isOpen_Ioo
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO q ⟨rat_mem_singularExampleOpen q, hcq, hqd⟩
  refine ⟨q - ε, q + ε, by linarith, ?_⟩
  rw [← Real.ball_eq_Ioo]
  exact hball

/-- The packing density equal to one on the open set inside the unit interval. -/
def singularExampleDensity : PackingDensity where
  value := (singularExampleOpen ∩ Ioo 0 1).indicator (fun _ => 1)
  measurable := measurable_const.indicator (singularExampleOpen_isOpen.measurableSet.inter
    measurableSet_Ioo)
  nonneg x := indicator_nonneg (fun _ _ => zero_le_one) x
  integrable := (integrable_indicator_iff (singularExampleOpen_isOpen.measurableSet.inter
    measurableSet_Ioo)).mpr (integrableOn_const (hs := (measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) |>.ne))
  bounded := ⟨1, fun x => indicator_le_self' (fun _ _ => zero_le_one) x⟩

theorem singularExampleDensity_pos_iff (x : ℝ) :
    0 < singularExampleDensity.value x ↔ x ∈ singularExampleOpen ∩ Ioo 0 1 := by
  change 0 < (singularExampleOpen ∩ Ioo 0 1).indicator (fun _ => (1:ℝ)) x ↔ _
  by_cases hx : x ∈ singularExampleOpen ∩ Ioo 0 1
  · simp [hx]
  · simp [hx]

theorem singularExampleDensity_compactSupport :
    HasCompactSupport singularExampleDensity.value := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1)) fun x hx => ?_
  change (singularExampleOpen ∩ Ioo 0 1).indicator (fun _ => (1:ℝ)) x = 0
  exact indicator_of_notMem (fun h => hx (Ioo_subset_Icc_self h.2)) _

theorem singularExampleDensity_mass_pos : 0 < ∫ x, singularExampleDensity.value x := by
  rw [integral_pos_iff_support_of_nonneg singularExampleDensity.nonneg
    singularExampleDensity.integrable]
  obtain ⟨a, b, hab, hsub⟩ := singularExampleOpen_interval (show (0:ℝ) < 1 by norm_num)
  have hsupp : Ioo a b ⊆ Function.support singularExampleDensity.value := fun x hx =>
    ((singularExampleDensity_pos_iff x).mpr (hsub hx)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsupp)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- The closed nowhere dense complement in the unit interval has positive length. -/
theorem singularExampleComplement_volume :
    0 < volume (Icc (0:ℝ) 1 \ singularExampleOpen) := by
  have h := le_measure_sdiff (μ := volume) (s₁ := Icc (0:ℝ) 1) (s₂ := singularExampleOpen)
  rw [Real.volume_Icc] at h
  have h2 : ENNReal.ofReal (1 - 0) - volume singularExampleOpen ≥
      ENNReal.ofReal 1 - ENNReal.ofReal (1/2) := by
    rw [sub_zero]; exact tsub_le_tsub_left singularExampleOpen_volume _
  have h3 : (0:ℝ≥0∞) < ENNReal.ofReal 1 - ENNReal.ofReal (1/2) := by
    rw [← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  exact h3.trans_le (h2.trans h)

end
end PersymmetricExtremals.Chains.Continuum
