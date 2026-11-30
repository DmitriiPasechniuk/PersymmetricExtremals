import PersymmetricExtremals.Finite.Article
import PersymmetricExtremals.Finite.OddSquares
import PersymmetricExtremals.Jacobi.OrderedReflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace PersymmetricExtremals

open Real Set
open scoped BigOperators
noncomputable section

/-- The angle of the Jacobi zero with printed index `i.val + 1`. -/
def edgeAngle {β : ℝ} (hβ : -1 < β) {n : ℕ} (i : Fin n) : ℝ :=
  arccos ((articleNodes β hβ n).value i)

/-- The reference angles in §2.2, in the same indexing. -/
def modelAngle (β : ℝ) {n : ℕ} (i : Fin n) : ℝ :=
  ((i.val : ℝ) + 1/2) * π / shiftedSize β n

def edgePotential (β t : ℝ) : ℝ := (1/4 - β^2) / (4 * cos (t/2)^2)

theorem shiftedSize_pos {β : ℝ} (hβ : -1 < β) {n : ℕ} (hn : 0 < n) :
    0 < shiftedSize β n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold shiftedSize
  linarith

theorem edgeAngle_properties {β : ℝ} (hβ : -1 < β) {n : ℕ} (i : Fin n) :
    edgeAngle hβ i ∈ Ioo 0 π ∧ cos (edgeAngle hβ i) = (articleNodes β hβ n).value i := by
  obtain ⟨hlo, hhi⟩ := articleNodes_interval hβ i
  exact ⟨⟨arccos_pos.mpr hhi, arccos_lt_pi.mpr hlo⟩, cos_arccos hlo.le hhi.le⟩

theorem edgeAngle_strictMono {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    StrictMono (fun i : Fin n => edgeAngle hβ i) := by
  intro i j hij
  exact arccos_lt_arccos (articleNodes_interval hβ j).1.le
    ((articleNodes β hβ n).strictAnti hij) (articleNodes_interval hβ i).2.le

theorem edgeAngle_reflected_trace {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    (∑ i : Fin n, 1 / (1 - (Jacobi.nodes β (-1/2) hβ (by norm_num) n).value i)) =
      (n : ℝ) * (n + β + 1/2) / (2 * (β+1)) := by
  have ha : -1 < (-1/2 : ℝ) := by norm_num
  calc
    _ = (∑ i : Fin n, 1 / Jacobi.shiftedRoots β (-1/2) hβ ha n i) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      change 1 / (1 - (1 - 2 * _)) = _
      rw [show ∀ x : ℝ, 1 - (1 - 2*x) = 2*x from fun x => by ring]
      rw [div_div, mul_comm]
    _ = _ := by
      rw [Jacobi.shifted_inverse_root_sum hβ ha]
      field_simp [show β+1 ≠ 0 by linarith]
      ring

/-- The full chain of bounds from the reflected inverse-root trace. -/
theorem edgeAngle_reflection_bounds {β : ℝ} (hβ : -1 < β) {n : ℕ} (i : Fin n) :
    let t := π-edgeAngle hβ i
    let S := (n:ℝ)*(n+β+1/2)
    1/(1-cos t) ≤ S/(2*(β+1)) ∧
    2*sqrt ((β+1)/S) ≤ 2*sin (t/2) ∧ 2*sin (t/2) ≤ t := by
  intro t S
  let Z := Jacobi.nodes β (-1/2) hβ (by norm_num) n
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hS : 0 < S := mul_pos (by linarith) (by linarith)
  have ht : t ∈ Ioo 0 π := by
    have h := (edgeAngle_properties hβ i).1
    exact ⟨sub_pos.mpr h.2, sub_lt_self _ h.1⟩
  have hcos : cos t = Z.value i.rev := by
    dsimp only [t, Z]
    rw [cos_pi_sub, (edgeAngle_properties hβ i).2]
    exact (Jacobi.nodes_reflection hβ (by norm_num) i).symm
  have hdist : 0 < 1-cos t := by
    rw [hcos]
    exact sub_pos.mpr (Jacobi.nodes_interval hβ (by norm_num) i.rev).2
  have hs := Finset.single_le_sum (f := fun j : Fin n => 1/(1-Z.value j))
    (fun j _ => (one_div_pos.mpr (sub_pos.mpr (Jacobi.nodes_interval hβ (by norm_num) j).2)).le)
    (Finset.mem_univ i.rev)
  rw [← hcos, show (∑ j : Fin n, 1/(1-Z.value j)) = _ from edgeAngle_reflected_trace hβ n] at hs
  have htrig : 1 - cos t = 2 * sin (t/2)^2 := by
    have h := cos_two_mul (t/2)
    rw [show 2*(t/2) = t by ring] at h
    linarith [sin_sq_add_cos_sq (t/2)]
  have hsin : 0 ≤ sin (t/2) := sin_nonneg_of_nonneg_of_le_pi
    (by linarith [ht.1]) (by linarith [ht.2, pi_pos])
  refine ⟨hs, ?_, by linarith [sin_le (show 0 ≤ t/2 by linarith [ht.1])]⟩
  have hp := (div_le_div_iff₀ hdist (show 0 < 2*(β+1) by linarith)).mp hs
  change 1*(2*(β+1)) ≤ S*(1-cos t) at hp
  rw [htrig] at hp
  apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (2:ℝ))
  apply le_of_sq_le_sq _ hsin
  rw [sq_sqrt (div_nonneg (by linarith) hS.le)]
  apply (div_le_iff₀ hS).mpr
  nlinarith only [hp]

theorem edgeAngle_far {β : ℝ} (hβ : -1 < β) {n : ℕ} (i : Fin n) :
    2 * sqrt (β+1) / shiftedSize β n ≤ π - edgeAngle hβ i := by
  let S := (n:ℝ)*(n+β+1/2)
  let r := shiftedSize β n
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hS : 0 < S := mul_pos (by linarith) (by linarith)
  have hr : 0 < r := shiftedSize_pos hβ (Nat.zero_lt_of_lt i.isLt)
  have hmass : S ≤ r^2 := by
    dsimp [S,r,shiftedSize]
    nlinarith [sq_nonneg (β+1/2)]
  have hR : sqrt S ≤ r := (sqrt_le_sqrt hmass).trans_eq (sqrt_sq hr.le)
  have h := edgeAngle_reflection_bounds hβ i
  have hb : 2*sqrt (β+1)/r ≤ 2*sqrt ((β+1)/S) := by
    rw [sqrt_div (by linarith : 0 ≤ β+1), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sqrt_nonneg _) (sqrt_pos.mpr hS) hR) (by norm_num)
  exact hb.trans (h.2.1.trans h.2.2)

theorem edgeEigenvalue_sum :
    HasSum (fun k : ℕ => edgeEigenvalue (k+1)) 1 := by
  have he : (fun k : ℕ => edgeEigenvalue (k+1)) =
      fun k : ℕ => (8/π^2) * (1 / (2*(k : ℝ)+1)^2) := by
    funext k
    unfold edgeEigenvalue
    push_cast
    have hk : 0 < 2*(k : ℝ)+1 := by positivity
    rw [show (k : ℝ)+1-1/2 = (2*(k:ℝ)+1)/2 by ring, div_pow]
    field_simp [pi_ne_zero, hk.ne']
    norm_num
  rw [he]
  convert odd_reciprocal_squares.mul_left (8/π^2) using 1
  field_simp [pi_ne_zero]

end
end PersymmetricExtremals
