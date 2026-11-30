import PersymmetricExtremals.Finite.CosineLegendreEdgeEstimate

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

private theorem legendreNode_le_of_val_le (hβ : -1 < β) {i j : Fin (n+1)} (h : i.val ≤ j.val) :
    legendreNode β n i ≤ legendreNode β n j := by
  by_contra! hi
  exact h.not_gt ((legendreNode_lt_iff hβ j i).mp hi)

theorem legendreEdge_left_bounds {i : Fin (n+1)} (hβ : -1 < β) (m : Fin n) {B : ℝ}
    (hB : 0 < B) (hi : legendreNode β n i ≤ π/2) (hm : m.val < i.val)
    (hb : ∀ s ∈ Icc 0 (legendreNode β n i),
      |leftKernelBranch (legendreNode β n i) s| +
        |iteratedDeriv 2 (leftKernelBranch (legendreNode β n i)) s| +
        |iteratedDeriv 3 (leftKernelBranch (legendreNode β n i)) s| ≤
          B*legendreLog (legendreNode β n i) ∧
      |iteratedDeriv 1 (leftKernelBranch (legendreNode β n i)) s| ≤
        B*legendreLog (legendreNode β n i)*s) :
    let t := legendreNode β n i
    let ℓ := legendreLog t
    let b := legendreNode β n m.succ
    let x := legendreEdge β n m
    b/π ≤ sin x ∧ sin x ≤ b ∧
    legendreEdgeMaximum β n i m 1 ≤ B*ℓ*b ∧
    legendreEdgeMaximum β n i m 2 ≤ B*ℓ ∧ legendreEdgeMaximum β n i m 3 ≤ B*ℓ := by
  dsimp only
  let t := legendreNode β n i
  let ℓ := legendreLog t
  let a := legendreNode β n m.castSucc
  let b := legendreNode β n m.succ
  let x := legendreEdge β n m
  have ha := (legendreNode_mem hβ m.castSucc).1
  have hbt : b ≤ t := legendreNode_le_of_val_le hβ (show m.val+1 ≤ i.val from hm)
  have hxm := legendreEdge_between hβ m
  have hxp : 0 < x := ha.trans hxm.1
  have hxp' : x ≤ π/2 := hxm.2.le.trans (hbt.trans hi)
  have hℓ := (by norm_num : (0:ℝ) ≤ 1).trans (legendreLog_ge_one
    (legendreNode_mem hβ i).1 (legendreNode_mem hβ i).2.le)
  have hblo : b/π ≤ sin x := by
    have hx := (legendreEdge_geometry hβ m).2.1
    have h := mul_le_sin hxp.le hxp'
    have hx' : b ≤ 2*x := by
      change x = (a+b)/2 at hx
      linarith only [ha,hx]
    calc
      b/π ≤ (2*x)/π := div_le_div_of_nonneg_right hx' pi_pos.le
      _ = 2/π*x := by ring
      _ ≤ sin x := h
  have hhi : sin x ≤ b := (sin_le hxp.le).trans hxm.2.le
  have hsub : legendreEdgeCell β n m ⊆ Icc 0 t := by
    intro s hs
    obtain ⟨hs₁,hs₂⟩ := hs
    exact ⟨ha.le.trans hs₁,hs₂.trans hbt⟩
  have he : legendreEdgeBranch β n i m = leftKernelBranch t := by
    rw [legendreEdgeBranch, ite_eq_right hm.not_ge]
  refine ⟨hblo,hhi,?_,?_,?_⟩
  · apply edge_max_le hβ i m (by norm_num) (by norm_num)
    intro s hs
    rw [he]
    exact ((hb s (hsub hs)).2).trans (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hB.le hℓ))
  · apply edge_max_le hβ i m (by norm_num) (by norm_num)
    intro s hs
    rw [he]
    have h := (hb s (hsub hs)).1
    linarith only [h,abs_nonneg (leftKernelBranch t s),
      abs_nonneg (iteratedDeriv 3 (leftKernelBranch t) s)]
  · apply edge_max_le hβ i m (by norm_num) (by norm_num)
    intro s hs
    rw [he]
    have h := (hb s (hsub hs)).1
    linarith only [h,abs_nonneg (leftKernelBranch t s),
      abs_nonneg (iteratedDeriv 2 (leftKernelBranch t) s)]

theorem legendreEdge_left_summand_bound {i : Fin (n+1)} (hβ : -1 < β)
    (m : Fin n) {B : ℝ} (hB : 0 < B) (hi : legendreNode β n i ≤ π/2) (hm : m.val < i.val)
    (hb : ∀ s ∈ Icc 0 (legendreNode β n i),
      |leftKernelBranch (legendreNode β n i) s| +
        |iteratedDeriv 2 (leftKernelBranch (legendreNode β n i)) s| +
        |iteratedDeriv 3 (leftKernelBranch (legendreNode β n i)) s| ≤
          B*legendreLog (legendreNode β n i) ∧
      |iteratedDeriv 1 (leftKernelBranch (legendreNode β n i)) s| ≤
        B*legendreLog (legendreNode β n i)*s) :
    legendreEdgeSummand β n i m ≤
      (π^2+4*π+6)*B^2*(legendreLog (legendreNode β n i))^2*legendreNode β n m.succ := by
  let ℓ := legendreLog (legendreNode β n i)
  let b := legendreNode β n m.succ
  have hℓ : 0 ≤ ℓ := zero_le_one.trans (legendreLog_ge_one
    (legendreNode_mem hβ i).1 (legendreNode_mem hβ i).2.le)
  have hb₀ : 0 < b := (legendreNode_mem hβ m.succ).1
  have hbπ : b ≤ π := (legendreNode_mem hβ m.succ).2.le
  obtain ⟨hlo,hup,h₁,h₂,h₃⟩ := legendreEdge_left_bounds hβ m hB hi hm hb
  have hSin (s : ℝ) (hs : s ∈ legendreEdgeCell β n m) : sin s ≤ b :=
    (sin_le (legendreEdgeCell_subset_angular hβ m hs).1.le).trans hs.2
  have h := legendreEdgeSummand_le hβ i m
    (show 0 ≤ B*ℓ*b by positivity) hSin (div_pos hb₀ pi_pos) hlo hup h₁ h₂ h₃
  have he : (B*ℓ*b)^2/(b/π)+b*(B*ℓ*b)*(B*ℓ)+
      ((b*(B*ℓ*b)^2+4*(B*ℓ*b)*(B*ℓ))+2*b*((B*ℓ)^2+(B*ℓ*b)*(B*ℓ))) =
        B^2*ℓ^2*b*(b^2+3*b+π+6) := by
    field_simp [hb₀.ne',pi_ne_zero]
    ring
  change legendreEdgeSummand β n i m ≤ (π^2+4*π+6)*B^2*ℓ^2*b
  refine h.trans ?_
  rw [he]
  have hpoly : b^2+3*b+π+6 ≤ π^2+4*π+6 :=
    by linarith only [pow_le_pow_left₀ hb₀.le hbπ 2,hbπ]
  calc
    _ ≤ B^2*ℓ^2*b*(π^2+4*π+6) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = _ := by ring

theorem legendreEdge_right_derivative_bound {i : Fin (n+1)} (hβ : -1 < β) (m : Fin n)
    {B : ℝ} (hB : 0 < B) (hm : i.val ≤ m.val)
    (hb : ∀ s ∈ Icc (legendreNode β n i) π,
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDeriv j (rightKernelBranch (legendreNode β n i)) s| ≤ B/s^j)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    legendreEdgeMaximum β n i m j ≤ B/(legendreNode β n m.castSucc)^j := by
  let a := legendreNode β n m.castSucc
  let t := legendreNode β n i
  have ha := (legendreNode_mem hβ m.castSucc).1
  have hta : t ≤ a := legendreNode_le_of_val_le hβ (show i.val ≤ m.castSucc.val from hm)
  apply edge_max_le hβ i m hj hj'
  intro s hs
  obtain ⟨hs₁,hs₂⟩ := hs
  have hle := hb s ⟨hta.trans hs₁,hs₂.trans (legendreNode_mem hβ m.succ).2.le⟩ j hj hj'
  rw [legendreEdgeBranch,ite_eq_left hm]
  exact hle.trans (div_le_div_of_nonneg_left hB.le (pow_pos ha _) (pow_le_pow_left₀ ha.le hs₁ _))

theorem legendreEdge_middle_sine {m : Fin n} (hβ : -1 < β)
    (hm : legendreEdge β n m ≤ 3*π/4) :
    let a := legendreNode β n m.castSucc
    let x := legendreEdge β n m
    a/(2*π) ≤ sin x ∧ sin x ≤ 4*a := by
  dsimp only
  let a := legendreNode β n m.castSucc
  let b := legendreNode β n m.succ
  let x := legendreEdge β n m
  have ha := legendreNode_mem hβ m.castSucc
  have hb := legendreNode_mem hβ m.succ
  have hai := legendreEdge_between hβ m
  have hx : x ∈ Ioo (0:ℝ) π := ⟨ha.1.trans hai.1,hai.2.trans hb.2⟩
  have hπ : a/4 ≤ π-x := by linarith only [ha.2,hm]
  have ha' : a/4 ≤ x := by linarith only [ha.1,hai.1]
  have h := linear_lower_sin ⟨hx.1.le,hx.2.le⟩
  refine ⟨?_,(sin_le hx.1.le).trans (hai.2.le.trans (legendreEdge_geometry hβ m).2.2.1)⟩
  calc
    a/(2*π) = (2/π)*(a/4) := by ring
    _ ≤ (2/π)*min x (π-x) := mul_le_mul_of_nonneg_left (le_min ha' hπ) (by positivity)
    _ ≤ sin x := h

theorem legendreEdge_middle_summand_bound {i : Fin (n+1)} (hβ : -1 < β)
    (m : Fin n) {B : ℝ} (hB : 0 < B) (hm : i.val ≤ m.val)
    (hx : legendreEdge β n m ≤ 3*π/4)
    (hb : ∀ s ∈ Icc (legendreNode β n i) π,
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDeriv j (rightKernelBranch (legendreNode β n i)) s| ≤ B/s^j) :
    legendreEdgeSummand β n i m ≤
      (4*π^2+2*π+24)*B^2/(legendreNode β n m.castSucc)^3 := by
  let a := legendreNode β n m.castSucc
  have ha := legendreNode_mem hβ m.castSucc
  have ha₀ : 0 < a := ha.1
  have h₁ := legendreEdge_right_derivative_bound hβ m hB hm hb (j := 1) (by norm_num) (by norm_num)
  simp only [pow_one] at h₁
  have h₂ := legendreEdge_right_derivative_bound hβ m hB hm hb (j := 2) (by norm_num) (by norm_num)
  have h₃ := legendreEdge_right_derivative_bound hβ m hB hm hb (j := 3) (by norm_num) (by norm_num)
  obtain ⟨hlo,hup⟩ := legendreEdge_middle_sine hβ hx
  have hS (s : ℝ) (hs : s ∈ legendreEdgeCell β n m) : sin s ≤ 4*a :=
    ((sin_le (legendreEdgeCell_subset_angular hβ m hs).1.le).trans hs.2).trans
      (legendreEdge_geometry hβ m).2.2.1
  have he := legendreEdgeSummand_le hβ i m (show 0 ≤ B/a by positivity)
    hS
    (div_pos ha₀ (by positivity)) hlo hup h₁ h₂ h₃
  have hcalc : (B/a)^2/(a/(2*π))+4*a*(B/a)*(B/a^3)+
      (4*a*(B/a)^2+4*(B/a)*(B/a^2)+2*(4*a)*((B/a^2)^2+(B/a)*(B/a^3))) =
        (4*a^2+2*π+24)*B^2/a^3 := by
    field_simp [ha₀.ne',pi_ne_zero]
    ring
  have hpoly : 4*a^2+2*π+24 ≤ 4*π^2+2*π+24 := by
    linarith only [pow_le_pow_left₀ ha₀.le ha.2.le 2]
  change legendreEdgeSummand β n i m ≤ (4*π^2+2*π+24)*B^2/a^3
  refine he.trans ?_
  rw [hcalc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly (sq_nonneg _))
    (pow_nonneg ha₀.le _)

theorem legendreEdge_far_sine {m : Fin n} (hβ : -1 < β)
    (hm : 3*π/4 < legendreEdge β n m) :
    let a := legendreNode β n m.castSucc
    let x := legendreEdge β n m
    π/2 < a ∧ (π-a)/π ≤ sin x ∧ sin x ≤ 1 := by
  dsimp only
  let a := legendreNode β n m.castSucc
  let x := legendreEdge β n m
  have hai := legendreEdge_between hβ m
  have ha := legendreNode_mem hβ m.castSucc
  have hb := legendreNode_mem hβ m.succ
  have hx : x ∈ Ioo (0:ℝ) π := ⟨ha.1.trans hai.1,hai.2.trans hb.2⟩
  have hxm : π-a ≤ 2*(π-x) := (legendreEdge_geometry hβ m).2.2.2
  have ha' : π/2 < a := by linarith only [hm,hxm]
  have hmid : min x (π-x) = π-x := min_eq_right (by linarith only [hm,pi_pos])
  refine ⟨ha',?_,sin_le_one _⟩
  have h := linear_lower_sin ⟨hx.1.le,hx.2.le⟩
  change (2/π)*min x (π-x) ≤ sin x at h
  rw [hmid] at h
  calc
    _ ≤ (2*(π-x))/π := div_le_div_of_nonneg_right hxm pi_pos.le
    _ = (2/π)*(π-x) := by ring
    _ ≤ _ := h

theorem legendreEdge_far_derivative_bounds {i : Fin (n+1)} (hβ : -1 < β)
    (m : Fin n) {B : ℝ} (hB : 0 < B) (hm : i.val ≤ m.val)
    (hx : 3*π/4 < legendreEdge β n m)
    (hb : ∀ s ∈ Icc (legendreNode β n i) π,
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDeriv j (rightKernelBranch (legendreNode β n i)) s| ≤ B/s^j)
    (hslope : ∀ s ∈ Icc (legendreNode β n i) π, π/2 ≤ s →
      |iteratedDeriv 1 (rightKernelBranch (legendreNode β n i)) s| ≤ B*(π-s)) :
    legendreEdgeMaximum β n i m 1 ≤ B*(π-legendreNode β n m.castSucc) ∧
    legendreEdgeMaximum β n i m 2 ≤ B ∧ legendreEdgeMaximum β n i m 3 ≤ B := by
  let a := legendreNode β n m.castSucc
  let t := legendreNode β n i
  let d := π-a
  have ha' := (legendreEdge_far_sine hβ hx).1
  have ha := legendreNode_mem hβ m.castSucc
  have hta : t ≤ a := legendreNode_le_of_val_le hβ (show i.val ≤ m.castSucc.val from hm)
  have h₁ : legendreEdgeMaximum β n i m 1 ≤ B*d := by
    apply edge_max_le hβ i m (by norm_num) (by norm_num)
    intro s hs
    obtain ⟨hs₁,hs₂⟩ := hs
    rw [legendreEdgeBranch,ite_eq_left hm]
    have hh := hslope s ⟨hta.trans hs₁,hs₂.trans (legendreNode_mem hβ m.succ).2.le⟩
      (ha'.le.trans hs₁)
    exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hs₁ _) hB.le)
  have hrest {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
      legendreEdgeMaximum β n i m j ≤ B := by
    have h := legendreEdge_right_derivative_bound hβ m hB hm hb hj hj'
    have ha₁ : 1 ≤ a := by linarith only [ha',pi_gt_three]
    have hp : 1 ≤ a^j := one_le_pow₀ ha₁
    refine h.trans ((div_le_iff₀ (pow_pos ha.1 _)).mpr ?_)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hB.le
  exact ⟨h₁,hrest (by norm_num) (by norm_num),hrest (by norm_num) (by norm_num)⟩

theorem legendreEdge_far_summand_bound {i : Fin (n+1)} (hβ : -1 < β)
    (m : Fin n) {B : ℝ} (hB : 0 < B) (hm : i.val ≤ m.val)
    (hx : 3*π/4 < legendreEdge β n m)
    (hb : ∀ s ∈ Icc (legendreNode β n i) π,
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDeriv j (rightKernelBranch (legendreNode β n i)) s| ≤ B/s^j)
    (hslope : ∀ s ∈ Icc (legendreNode β n i) π, π/2 ≤ s →
      |iteratedDeriv 1 (rightKernelBranch (legendreNode β n i)) s| ≤ B*(π-s)) :
    legendreEdgeSummand β n i m ≤ (2*π^2+7*π+2)*B^2 := by
  let a := legendreNode β n m.castSucc
  let d := π-a
  obtain ⟨_,hlo,hup⟩ := legendreEdge_far_sine hβ hx
  have ha := legendreNode_mem hβ m.castSucc
  have hd : 0 < d := sub_pos.mpr ha.2
  have hdπ : d ≤ π := sub_le_self _ ha.1.le
  obtain ⟨h₁,h₂,h₃⟩ := legendreEdge_far_derivative_bounds hβ m hB hm hx hb hslope
  have he := legendreEdgeSummand_le hβ i m (show 0 ≤ B*d by positivity)
    (fun s _ => sin_le_one s) (div_pos hd pi_pos) hlo hup h₁
    h₂ h₃
  have hcalc : (B*d)^2/(d/π)+1*(B*d)*B+
      (1*(B*d)^2+4*(B*d)*B+2*1*(B^2+(B*d)*B)) =
      (d^2+7*d+π*d+2)*B^2 := by
    field_simp [hd.ne',pi_ne_zero]
    ring
  refine he.trans ?_
  rw [hcalc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [pow_le_pow_left₀ hd.le hdπ 2,hdπ,mul_le_mul_of_nonneg_left hdπ pi_pos.le]

end
end PersymmetricExtremals.Finite.CosineModel
