import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic

/-! Finite interval data.
-/
namespace PersymmetricExtremals.Chains.Packing
noncomputable section
open Set MeasureTheory Real
open scoped BigOperators

/-- Finite interval data. Half-open cells remove endpoint overlaps; closed-interval
density is proved equal almost everywhere below.
-/
structure Blocks (ι : Type*) where
  /-- Left endpoint of each density block. -/
  left : ι → ℝ
  /-- Right endpoint of each density block. -/
  right : ι → ℝ
  /-- Constant nonnegative density height on each block. -/
  height : ι → ℝ
  /-- Every block has nonnegative length. -/
  left_le_right : ∀ i, left i ≤ right i
  /-- Every block height is nonnegative. -/
  height_nonneg : ∀ i, 0 ≤ height i
  /-- Half-open block intervals are pairwise disjoint, so their masses and energy contributions add. -/
  disjoint : Pairwise fun i j => Disjoint (Ioc (left i) (right i)) (Ioc (left j) (right j))

namespace Blocks
variable {ι : Type*} [Fintype ι] (B : Blocks ι)

/-- The step function equal to the height `h_i` on each cell `(l_i, r_i]`.
-/
def amplitude (x : ℝ) : ℝ := ∑ i, (Ioc (B.left i) (B.right i)).indicator (fun _ => B.height i) x
/-- The step density equal to `h_i²` on each cell `(l_i, r_i]`.
-/
def density (x : ℝ) : ℝ := ∑ i, (Ioc (B.left i) (B.right i)).indicator (fun _ => B.height i ^ 2) x
/-- The step density equal to `h_i²` on each closed cell `[l_i, r_i]`.
-/
def closedDensity (x : ℝ) : ℝ :=
  ∑ i, (Icc (B.left i) (B.right i)).indicator (fun _ => B.height i ^ 2) x

/-- The bound `0 ≤ B.amplitude x`. -/
theorem amplitude_nonneg (x : ℝ) : 0 ≤ B.amplitude x := by
  apply Finset.sum_nonneg
  intro i _
  exact indicator_nonneg (fun _ _ => B.height_nonneg i) x

/-- The identity `B.amplitude x ^ p = ∑ i, (Ioc (B.left i) (B.right i)).indicator (fun _ =>
B.height i ^ p) x`.
-/
theorem power_amplitude (p : ℕ) (hp : p ≠ 0) (x : ℝ) :
    B.amplitude x ^ p = ∑ i, (Ioc (B.left i) (B.right i)).indicator (fun _ => B.height i ^ p) x := by
  classical
  by_cases hx : ∃ i, x ∈ Ioc (B.left i) (B.right i)
  · obtain ⟨i, hi⟩ := hx
    have hz (j : ι) (hji : j ≠ i) : x ∉ Ioc (B.left j) (B.right j) := by
      intro hj
      exact Set.disjoint_left.mp (B.disjoint hji) hj hi
    have hs (q : ℕ) :
        (∑ j, (Ioc (B.left j) (B.right j)).indicator (fun _ => B.height j ^ q) x) = B.height i ^ q := by
      rw [Finset.sum_eq_single i (fun j _ hji => indicator_of_notMem (hz j hji) _) (by simp)]
      exact indicator_of_mem hi _
    have ha : B.amplitude x = B.height i := by
      simpa [amplitude] using hs 1
    rw [ha, hs]
  · have hz : ∀ i, x ∉ Ioc (B.left i) (B.right i) := by simpa using hx
    simp [amplitude, indicator_of_notMem, hz, hp]

/-- The identity `B.density x = B.amplitude x ^ 2`. -/
theorem density_eq_square (x : ℝ) : B.density x = B.amplitude x ^ 2 :=
  (B.power_amplitude 2 (by norm_num) x).symm

/-- The bound `0 ≤ B.density x`. -/
theorem density_nonneg (x : ℝ) : 0 ≤ B.density x := by rw [B.density_eq_square]; positivity

/-- The identity `sqrt (B.density x) = B.amplitude x`. -/
theorem sqrt_density (x : ℝ) : sqrt (B.density x) = B.amplitude x := by rw [B.density_eq_square, sqrt_sq (B.amplitude_nonneg x)]

/-- The identity `(∫ x, B.amplitude x ^ p) = ∑ i, B.height i ^ p * (B.right i - B.left i)`. -/
theorem integral_power (p : ℕ) (hp : p ≠ 0) :
    (∫ x, B.amplitude x ^ p) = ∑ i, B.height i ^ p * (B.right i - B.left i) := by
  simp_rw [B.power_amplitude p hp]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator measurableSet_Ioc, setIntegral_const,
      volume_real_Ioc_of_le (B.left_le_right i)]
    simp [mul_comm]
  · intro i _
    exact (integrableOn_const (hs := by rw [volume_Ioc]; exact ENNReal.ofReal_ne_top) :
      IntegrableOn (fun _ : ℝ => B.height i ^ p)
      (Ioc (B.left i) (B.right i)) volume).integrable_indicator measurableSet_Ioc

/-- The identity `(∫ x, B.density x) = ∑ i, B.height i ^ 2 * (B.right i - B.left i)`. -/
theorem mass : (∫ x, B.density x) =
    ∑ i, B.height i ^ 2 * (B.right i - B.left i) := by
  simp_rw [B.density_eq_square]
  exact B.integral_power 2 (by norm_num)

/-- The identity `(∫ x, sqrt (B.density x)) = ∑ i, B.height i * (B.right i - B.left i)`. -/
theorem root_mass : (∫ x, sqrt (B.density x)) =
    ∑ i, B.height i * (B.right i - B.left i) := by
  simp_rw [B.sqrt_density]
  simpa using B.integral_power 1 (by norm_num)

/-- The identity `(∫ x, B.density x * sqrt (B.density x)) = ∑ i, B.height i ^ 3 * (B.right i -
B.left i)`.
-/
theorem energy : (∫ x, B.density x * sqrt (B.density x)) =
    ∑ i, B.height i ^ 3 * (B.right i - B.left i) := by
  simp_rw [B.sqrt_density, B.density_eq_square, ← pow_succ]
  exact B.integral_power 3 (by norm_num)

/-- The identity `(∫ x, B.density x ^ (3 / 2 : ℝ)) = ∑ i, B.height i ^ 3 * (B.right i - B.left
i)`.
-/
theorem energy_rpow : (∫ x, B.density x ^ (3 / 2 : ℝ)) =
    ∑ i, B.height i ^ 3 * (B.right i - B.left i) := by
  have he (x : ℝ) : B.density x ^ (3 / 2 : ℝ) = B.density x * sqrt (B.density x) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      rpow_add' (B.density_nonneg x) (by norm_num : (1 + 1 / 2 : ℝ) ≠ 0),
      rpow_one, ← sqrt_eq_rpow]
  simp_rw [he]
  exact B.energy

/-- The closed-cell and half-open-cell densities agree almost everywhere. -/
theorem closedDensity_ae : B.closedDensity =ᵐ[volume] B.density := by
  have hx : ∀ᵐ x : ℝ ∂volume, ∀ i : ι, x ≠ B.left i := by
    exact ae_all_iff.mpr (fun i => volume.ae_ne (B.left i))
  filter_upwards [hx] with x hx
  apply Finset.sum_congr rfl
  intro i _
  have hm : x ∈ Icc (B.left i) (B.right i) ↔ x ∈ Ioc (B.left i) (B.right i) := by
    simp only [mem_Icc, mem_Ioc]
    exact and_congr_left (fun _ => lt_iff_le_and_ne.trans (by simp [hx i, ne_comm])) |>.symm
  simp only [indicator, hm]

/-- The bound `0 ≤ B.closedDensity x`. -/
theorem closedDensity_nonneg (x : ℝ) : 0 ≤ B.closedDensity x := by
  apply Finset.sum_nonneg
  intro i _
  exact indicator_nonneg (fun _ _ => sq_nonneg _) x

/-- The bound `B.closedDensity x ≤ ∑ i, B.height i ^ 2`. -/
theorem closedDensity_bound (x : ℝ) : B.closedDensity x ≤ ∑ i, B.height i ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hx : x ∈ Icc (B.left i) (B.right i)
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx, sq_nonneg]

/-- Measurability: `Measurable B.closedDensity`. -/
theorem closedDensity_measurable : Measurable B.closedDensity := by
  unfold closedDensity
  exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Icc)

/-- Integrability: `Integrable B.closedDensity`. -/
theorem closedDensity_integrable : Integrable B.closedDensity := by
  apply integrable_finsetSum
  intro i _
  exact (integrableOn_const (hs := by rw [volume_Icc]; exact ENNReal.ofReal_ne_top) :
    IntegrableOn (fun _ : ℝ => B.height i ^ 2) (Icc (B.left i) (B.right i)) volume).integrable_indicator
      measurableSet_Icc

/-- The closed-cell density has compact support. -/
theorem closedDensity_compactSupport : HasCompactSupport B.closedDensity := by
  apply HasCompactSupport.intro (isCompact_iUnion (fun i : ι =>
    (isCompact_Icc : IsCompact (Icc (B.left i) (B.right i)))))
  intro x hx
  apply Finset.sum_eq_zero
  intro i _
  exact indicator_of_notMem (fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩)) _

/-- The identity `(∫ x, B.closedDensity x) = ∑ i, B.height i ^ 2 * (B.right i - B.left i)`. -/
theorem closed_mass : (∫ x, B.closedDensity x) =
    ∑ i, B.height i ^ 2 * (B.right i - B.left i) :=
  (integral_congr_ae B.closedDensity_ae).trans B.mass

/-- The identity `(∫ x, sqrt (B.closedDensity x)) = ∑ i, B.height i * (B.right i - B.left i)`. -/
theorem closed_root_mass : (∫ x, sqrt (B.closedDensity x)) =
    ∑ i, B.height i * (B.right i - B.left i) := by
  apply Eq.trans (integral_congr_ae ?_) B.root_mass
  filter_upwards [B.closedDensity_ae] with x hx
  rw [hx]

/-- The identity `(∫ x, B.closedDensity x ^ (3 / 2 : ℝ)) = ∑ i, B.height i ^ 3 * (B.right i -
B.left i)`.
-/
theorem closed_energy : (∫ x, B.closedDensity x ^ (3 / 2 : ℝ)) =
    ∑ i, B.height i ^ 3 * (B.right i - B.left i) := by
  apply Eq.trans (integral_congr_ae ?_) B.energy_rpow
  filter_upwards [B.closedDensity_ae] with x hx
  rw [hx]

end Blocks
end
end PersymmetricExtremals.Chains.Packing
