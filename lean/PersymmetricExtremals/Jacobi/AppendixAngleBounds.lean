import PersymmetricExtremals.Jacobi.EdgeComparison
import Mathlib.Algebra.Order.Floor.Ring

namespace PersymmetricExtremals

open Real Set
noncomputable section

/-- The printed index counted inward from the far end. -/
def appendixFarIndex {n : ℕ} (i : Fin (n+1)) : ℕ := n+1-i.val

theorem appendixFarIndex_pos {n : ℕ} (i : Fin (n+1)) :
    0 < appendixFarIndex i := by
  unfold appendixFarIndex
  have := i.isLt
  omega

theorem modelAngle_far_formula {β : ℝ} (hβ : -1 < β) {n : ℕ} (i : Fin (n+1)) :
    π-modelAngle β i =
      ((appendixFarIndex i:ℝ)+β/2-1/4)*π/shiftedSize β (n+1) := by
  have hi : i.val ≤ n+1 := i.isLt.le
  unfold modelAngle appendixFarIndex
  rw [Nat.cast_sub hi]
  push_cast
  have he : ((n:ℝ)+1)-i.val+β/2-1/4 = shiftedSize β (n+1)-(i.val+1/2) := by
    unfold shiftedSize
    push_cast
    ring
  rw [he, sub_mul, sub_div]
  have hN := (shiftedSize_pos hβ (Nat.succ_pos n)).ne'
  field_simp [hN]

theorem appendix_angle_bounds {β : ℝ} (hβ : -1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let N := shiftedSize β (n+1)
      let k := (i.val:ℝ)+1
      let κ := (appendixFarIndex i:ℝ)
      c*k/N ≤ edgeAngle hβ i ∧ edgeAngle hβ i ≤ C*k/N ∧
      c*k/N ≤ modelAngle β i ∧ modelAngle β i ≤ C*k/N ∧
      c*κ/N ≤ π-edgeAngle hβ i ∧ π-edgeAngle hβ i ≤ C*κ/N ∧
      c*κ/N ≤ π-modelAngle β i ∧ π-modelAngle β i ≤ C*κ/N := by
  let a := |(1/4:ℝ)-β^2|
  let E := angleErrorConstant β
  let d := 2*sqrt (β+1)
  let M := 2+a
  let F := 1+E/d
  let U := 1+|β/2-1/4|
  let c := min (π/(2*M)) (π/(4*F))
  let C := max (π+E) (π*U+E)
  have hd : 0 < d := by dsimp [d]; positivity [show 0 < β+1 by linarith]
  have hE : 0 ≤ E := angleErrorConstant_nonneg β
  have hM : 1 ≤ M := by dsimp [M,a]; linarith only [abs_nonneg ((1/4:ℝ)-β^2)]
  have hF : 1 ≤ F := le_add_of_nonneg_right (div_nonneg hE hd.le)
  have hU : 1 ≤ U := le_add_of_nonneg_right (abs_nonneg _)
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (div_pos pi_pos (by positivity [hM])) (div_pos pi_pos (by positivity [hF]))
  have hC : 0 < C := (add_pos_of_pos_of_nonneg pi_pos hE).trans_le (le_max_left _ _)
  refine ⟨c,C,hc,hC,?_⟩
  intro n i
  dsimp only
  let N := shiftedSize β (n+1)
  let k := (i.val:ℝ)+1
  let κ := (appendixFarIndex i:ℝ)
  let t := edgeAngle hβ i
  let s := modelAngle β i
  have hN : 0 < N := shiftedSize_pos hβ (Nat.succ_pos _)
  have hk : 1 ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hκ : 1 ≤ κ := by
    change (1:ℝ) ≤ (appendixFarIndex i:ℝ)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (appendixFarIndex_pos i).ne'
  have ht := (edgeAngle_properties hβ i).1
  have herror : |t-s| ≤ E/N := edgeAngle_global_error hβ n i
  have htd : t ≤ s+E/N := by linarith only [(le_abs_self (t-s)).trans herror]
  have hsd : s ≤ t+E/N := by linarith only [(neg_le_abs (t-s)).trans herror]
  have hs₁ : (π/2)*k/N ≤ s := by
    unfold s modelAngle
    apply div_le_div_of_nonneg_right _ hN.le
    dsimp [k]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) pi_pos.le]
  have hs₂ : s ≤ π*k/N := by
    unfold s modelAngle
    apply div_le_div_of_nonneg_right _ hN.le
    dsimp [k]
    nlinarith only [pi_pos]
  have hsπ : s < π := by
    dsimp [s, modelAngle, N]
    apply (div_lt_iff₀ hN).mpr
    have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    dsimp [N, shiftedSize]
    push_cast
    rw [mul_comm π]
    exact mul_lt_mul_of_pos_right (by linarith) pi_pos
  have htM : s ≤ M*t := by
    by_cases hb : t ≤ 2*π/3
    · have hNₗ : (3/4:ℝ) ≤ N := by
        have h := shiftedSize_lower hβ (Nat.succ_pos n)
        push_cast at h
        linarith only [h, Nat.cast_nonneg (α := ℝ) n]
      have hden : 1 ≤ 2*N^2 := by
        nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) hNₗ 2]
      have ha : a/(2*N^2) ≤ a := by
        apply (div_le_iff₀ (by positivity)).mpr
        have hp := mul_le_mul_of_nonneg_left hden (abs_nonneg ((1/4:ℝ)-β^2))
        simpa only [mul_one] using hp
      have he : |t-s| ≤ (a/(2*N^2))*t := edgeAngle_near_error hβ n i hb
      have he' : |t-s| ≤ a*t := he.trans (mul_le_mul_of_nonneg_right ha ht.1.le)
      have hle := (neg_le_abs (t-s)).trans he'
      dsimp [M]
      nlinarith only [hle,ht.1]
    · have h' : π ≤ 2*t := by linarith only [lt_of_not_ge hb,pi_pos]
      exact hsπ.le.trans (h'.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (abs_nonneg ((1/4:ℝ)-β^2))) ht.1.le))
  have hf : d/N ≤ π-t := edgeAngle_far hβ i
  have hf₁ : (π/4)*κ/N ≤ π-s := by
    change (π/4)*κ/N ≤ π-modelAngle β i
    rw [modelAngle_far_formula hβ i]
    apply div_le_div_of_nonneg_right _ hN.le
    have hl : κ/4 ≤ κ+β/2-1/4 := by linarith only [hκ,hβ]
    have hp := mul_le_mul_of_nonneg_right hl pi_pos.le
    convert hp using 1
    ring
  have hf₂ : π-s ≤ π*U*κ/N := by
    change π-modelAngle β i ≤ π*U*κ/N
    rw [modelAngle_far_formula hβ i]
    apply div_le_div_of_nonneg_right _ hN.le
    have hu : κ+β/2-1/4 ≤ U*κ := by
      dsimp [U]
      have hmul := mul_le_mul_of_nonneg_left hκ (abs_nonneg (β/2-1/4))
      nlinarith only [le_abs_self (β/2-1/4),hmul]
    have hp := mul_le_mul_of_nonneg_right hu pi_pos.le
    convert hp using 1
    ring
  have hFd : π-s ≤ F*(π-t) := by
    have hd' := mul_le_mul_of_nonneg_left hf (div_nonneg hE hd.le)
    have eq : E/d*(d/N)=E/N := by field_simp [hd.ne',hN.ne']
    rw [eq] at hd'
    dsimp [F]
    nlinarith only [hd',htd]
  have hM' : 0 < M := (by norm_num : (0:ℝ) < 1).trans_le hM
  have hF' : 0 < F := (by norm_num : (0:ℝ) < 1).trans_le hF
  have hc₁ : c*k/N ≤ ((π/2)*k/N)/M := by
    calc
      _ ≤ (π/(2*M))*k/N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)) hN.le
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have hc₂ : c*κ/N ≤ ((π/4)*κ/N)/F := by
    calc
      _ ≤ (π/(4*F))*κ/N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)) hN.le
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have hm₁ : c*k/N ≤ t := hc₁.trans ((div_le_iff₀ hM').mpr (by
    rw [mul_comm t M]
    exact hs₁.trans htM))
  have hm₂ : c*κ/N ≤ π-t := hc₂.trans ((div_le_iff₀ hF').mpr (by
    rw [mul_comm (π-t) F]
    exact hf₁.trans hFd))
  have hg₁ : t ≤ C*k/N := by
    have hEk := div_le_div_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hk hE) hN.le
    have hupper : t ≤ (π+E)*k/N := by
      rw [add_mul,add_div]
      linarith only [htd,hs₂,hEk]
    exact hupper.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hN.le)
  have hg₂ : π-t ≤ C*κ/N := by
    have hEk := div_le_div_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hκ hE) hN.le
    have hupper : π-t ≤ (π*U+E)*κ/N := by
      rw [add_mul,add_div]
      linarith only [hsd,hf₂,hEk]
    exact hupper.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hN.le)
  have hsC : π ≤ C := le_trans (by linarith only [hE] : π ≤ π+E) (le_max_left _ _)
  have hfC : π*U ≤ C := le_trans (by linarith only [hE] : π*U ≤ π*U+E) (le_max_right _ _)
  refine ⟨hm₁,hg₁,?_,?_,hm₂,hg₂,?_,?_⟩
  · exact hc₁.trans (((div_le_self (by positivity) hM)).trans hs₁)
  · exact hs₂.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsC (by linarith)) hN.le)
  · exact hc₂.trans (((div_le_self (by positivity) hF)).trans hf₁)
  · exact hf₂.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfC (by linarith)) hN.le)

theorem appendix_tan_half_upper {t : ℝ} (ht : t ∈ Ioo 0 π) :
    tan (t/2) ≤ 2/(π-t) := by
  let d := (π-t)/2
  have hd : 0 < d := by dsimp [d]; linarith [ht.2]
  have hlt : d < π/2 := by dsimp [d]; linarith [ht.1]
  calc
    tan (t/2) = (tan d)⁻¹ := by
      rw [show t/2 = π/2-d by dsimp [d]; ring, tan_pi_div_two_sub]
    _ ≤ d⁻¹ := inv_anti₀ hd (le_tan hd.le hlt)
    _ = _ := by dsimp [d]; exact inv_div _ _

def appendixFarExceptions {β : ℝ} (hβ : -1 < β) (D : ℝ) (n : ℕ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => shiftedSize β (n+1)*(π-edgeAngle hβ i) < 2*D

theorem appendixFarExceptions_card {β : ℝ} (hβ : -1 < β) (D : ℝ) :
    ∃ m : ℕ, ∀ n : ℕ, (appendixFarExceptions hβ D n).card ≤ m := by
  obtain ⟨c,C,hc,_,hb⟩ := appendix_angle_bounds hβ
  refine ⟨⌈2*D/c⌉₊, fun n => ?_⟩
  let m := ⌈2*D/c⌉₊
  change (appendixFarExceptions hβ D n).card ≤ m
  rw [← Finset.card_range m]
  apply Finset.card_le_card_of_injOn (fun i => appendixFarIndex i)
  · intro i hi
    have hi' : shiftedSize β (n+1)*(π-edgeAngle hβ i) < 2*D :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    obtain ⟨_,_,_,_,hb',_,_,_⟩ := hb n i
    have hp : 0 < shiftedSize β (n+1) := shiftedSize_pos hβ (Nat.succ_pos _)
    have h := (div_le_iff₀ hp).mp hb'
    have hh : c*(appendixFarIndex i:ℝ) < 2*D := h.trans_lt (by simpa only [mul_comm] using hi')
    rw [Finset.mem_coe, Finset.mem_range]
    apply Nat.lt_ceil.mpr
    exact (lt_div_iff₀ hc).mpr (by simpa only [mul_comm] using hh)
  · intro i _ j _ hij
    apply Fin.ext
    change n+1-i.val = n+1-j.val at hij
    have hi := i.isLt
    have hj := j.isLt
    omega

end
end PersymmetricExtremals
