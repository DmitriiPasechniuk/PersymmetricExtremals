import PersymmetricExtremals.Finite.CosineLegendreProfile
import PersymmetricExtremals.Finite.CosineLegendreSums
import PersymmetricExtremals.Chains.SineContinuum.LegendreWeightedBounds

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem legendreInteriorCell_bounds (hβ : -1 < β) (m : Fin (n+1))
    (hm₀ : 0 < m.val) (hmₙ : m.val < n) {s : ℝ} (hs : s ∈ legendreCell β n m) :
    s ∈ Ioo (0:ℝ) π ∧ legendreNode β n m / 2 ≤ s := by
  let v := legendreShift β
  let h := legendreStep β n
  have hv := legendreShift_pos hβ
  have hh := legendreStep_pos hβ n
  have hm₁ : (1:ℝ) ≤ m.val := by exact_mod_cast hm₀
  have hmn' : (m.val:ℝ)+1 ≤ n := by exact_mod_cast hmₙ
  change legendreBoundary β n m.val ≤ s ∧ s ≤ legendreBoundary β n (m.val+1) at hs
  have hl : legendreBoundary β n m.val = (m.val+v-1/2)*h := by
    rw [legendreBoundary, ite_eq_right hm₀.ne', ite_eq_left hmₙ.le]
  have hr : legendreBoundary β n (m.val+1) = (m.val+v+1/2)*h := by
    rw [legendreBoundary, ite_eq_right (by omega), ite_eq_left (show m.val+1 ≤ n from hmₙ)]
    push_cast
    change ((m.val:ℝ)+1+v-1/2)*h = _
    ring
  rw [hl,hr] at hs
  have hs₀ : 0 < s := (mul_pos (by linarith only [hm₁,hv]) hh).trans_le hs.1
  have hsπ : s < π := hs.2.trans_lt (by
    rw [← legendreStep_mul hβ n]
    exact mul_lt_mul_of_pos_right (by linarith only [hmn',hv]) hh)
  refine ⟨⟨hs₀,hsπ⟩, (le_trans ?_ hs.1)⟩
  have he : ((m.val:ℝ)+v)/2 ≤ m.val+v-1/2 := by linarith only [hm₁,hv]
  calc
    _ = (m.val+v)/2*h := by unfold legendreNode; change (m.val+v)*h/2 = _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he hh.le

def legendreCellSecondValues (β : ℝ) (n : ℕ) (i m : Fin (n+1)) : Set ℝ :=
  let t := legendreNode β n i
  ((fun s => |iteratedDeriv 2 (fun x => sin x*leftKernelBranch t x) s|) ''
      (legendreCell β n m ∩ Iic t)) ∪
    ((fun s => |iteratedDeriv 2 (fun x => sin x*rightKernelBranch t x) s|) ''
      (legendreCell β n m ∩ Ici t))

/-- The maximum uses both traces when the cell contains the source. -/
def legendreCellSecondMax (β : ℝ) (n : ℕ) (i m : Fin (n+1)) : ℝ :=
  sSup (legendreCellSecondValues β n i m)

theorem legendreCellSecondValues_compact (hβ : -1 < β) (i m : Fin (n+1))
    (hm₀ : 0 < m.val) (hmₙ : m.val < n) :
    IsCompact (legendreCellSecondValues β n i m) := by
  let t := legendreNode β n i
  have hc : IsCompact (legendreCell β n m) := isCompact_Icc
  have hsubL : legendreCell β n m ∩ Iic t ⊆ Ioo (0:ℝ) π :=
    fun _ hs => (legendreInteriorCell_bounds hβ m hm₀ hmₙ hs.1).1
  have hsubR : legendreCell β n m ∩ Ici t ⊆ Ioo (0:ℝ) π :=
    fun _ hs => (legendreInteriorCell_bounds hβ m hm₀ hmₙ hs.1).1
  change IsCompact (_ ∪ _)
  exact ((hc.inter_right isClosed_Iic).image_of_continuousOn
      ((leftKernelBranch_weightSecond_continuousOn t).abs.mono hsubL)).union
    ((hc.inter_right isClosed_Ici).image_of_continuousOn
      ((rightKernelBranch_weightSecond_continuousOn t).abs.mono hsubR))

theorem legendreCellSecondValues_nonempty (hβ : -1 < β) (i m : Fin (n+1)) :
    (legendreCellSecondValues β n i m).Nonempty := by
  let t := legendreNode β n i
  let z := legendreNode β n m
  have h := legendreBoundary_atNode hβ m m
  have hz : z ∈ legendreCell β n m := ⟨(h.1.mpr le_rfl).le, (h.2.mpr le_rfl).le⟩
  rcases le_total z t with hleft | hright
  · exact ⟨_, Or.inl (mem_image_of_mem _ ⟨hz,hleft⟩)⟩
  · exact ⟨_, Or.inr (mem_image_of_mem _ ⟨hz,hright⟩)⟩

theorem legendreCellSecondMax_spec (hβ : -1 < β) (i m : Fin (n+1))
    (hm₀ : 0 < m.val) (hmₙ : m.val < n) :
    legendreCellSecondMax β n i m ∈ legendreCellSecondValues β n i m ∧
    ∀ w ∈ legendreCellSecondValues β n i m, w ≤ legendreCellSecondMax β n i m := by
  have hc := legendreCellSecondValues_compact hβ i m hm₀ hmₙ
  exact ⟨hc.sSup_mem (legendreCellSecondValues_nonempty hβ i m),
    fun _ hw => le_csSup hc.bddAbove hw⟩

def legendreInteriorVertices (n : ℕ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => 0 < i.val ∧ i.val < n

theorem legendreInteriorVertices_mem (m : Fin (n+1)) :
    m ∈ legendreInteriorVertices n ↔ 0 < m.val ∧ m.val < n := by
  simp [legendreInteriorVertices]

theorem legendre_sample_and_cellMax_bounds {β : ℝ} (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let t := legendreNode β n i
      let ℓ := legendreLog t
      t ≤ π/2 →
      (∀ m : Fin (n+1), |legendreSample β n i m| ≤ C*ℓ) ∧
      (∀ m ∈ legendreInteriorVertices n,
        legendreCellSecondMax β n i m ≤ 2*C*(ℓ+1/legendreNode β n m)) := by
  obtain ⟨B,hB,hB'⟩ := kernel_local_uniform_bounds
  obtain ⟨D,hD,hD'⟩ := kernelLocal_weightSecond_bounds
  let C := max B D
  have hC := hB.trans_le (le_max_left B D)
  refine ⟨C,hC,?_⟩
  intro n i
  dsimp only
  intro hi
  let t := legendreNode β n i
  let ℓ := legendreLog t
  have ht' := legendreNode_mem hβ i
  have ht : t ∈ Ioc (0:ℝ) (π/2) := ⟨ht'.1,hi⟩
  have hℓ : 0 ≤ ℓ := (by norm_num : (0:ℝ) ≤ 1).trans (legendreLog_ge_one ht.1 ht'.2.le)
  refine ⟨?_,?_⟩
  · intro m
    let z := legendreNode β n m
    have hz := legendreNode_mem hβ m
    change |kernel z t| ≤ C*ℓ
    rcases le_total z t with h | h
    · rw [kernel_left h]
      have hb := ((hB' t ht).1 z ⟨hz.1.le,h⟩).1
      exact (show |leftKernelBranch t z| ≤ B*ℓ from
        (le_add_of_nonneg_right (abs_nonneg _)).trans
          ((le_add_of_nonneg_right (abs_nonneg _)).trans hb)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ)
    · rw [kernel_right h]
      have hb := ((hB' t ht).2 z ⟨h,hz.2.le⟩).1
      apply hb.trans
      refine (mul_le_mul_of_nonneg_left (legendreLog_antitoneOn ht.1 hz.1 h) hB.le).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ
  · intro m hm
    obtain ⟨hm₀,hmₙ⟩ := (legendreInteriorVertices_mem m).mp hm
    let z := legendreNode β n m
    have hz := legendreNode_mem hβ m
    have hex := (legendreCellSecondMax_spec hβ i m hm₀ hmₙ).1
    change legendreCellSecondMax β n i m ∈ _ ∪ _ at hex
    rcases hex with ⟨s,hs,he⟩ | ⟨s,hs,he⟩
    · have ha := (legendreInteriorCell_bounds hβ m hm₀ hmₙ hs.1).1
      rw [← he]
      have hleft := (hD' t ht).1 s ⟨ha.1, hs.2⟩
      calc
        _ ≤ D*ℓ := hleft
        _ ≤ C*ℓ := mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ
        _ ≤ 2*C*(ℓ+1/z) := by
          have h₁ : 0 ≤ C*ℓ := by positivity
          have h₂ : 0 ≤ C*(1/z) := by positivity [hz.1]
          linarith only [h₁,h₂,show 2*C*(ℓ+1/z)=2*(C*ℓ)+2*(C*(1/z)) by ring]
    · have ha := legendreInteriorCell_bounds hβ m hm₀ hmₙ hs.1
      rw [← he]
      have hright := (hD' t ht).2 s ⟨hs.2, ha.1.2⟩
      have hp : 0 < z/2 := div_pos hz.1 (by norm_num)
      have hb : 1/s ≤ 2/z := by
        exact (one_div_le_one_div_of_le hp ha.2).trans_eq (by rw [one_div_div])
      calc
        _ ≤ D/s := hright
        _ ≤ C/s := div_le_div_of_nonneg_right (le_max_right _ _) ha.1.1.le
        _ ≤ C*(2/z) := by rw [← mul_one_div C s]; exact mul_le_mul_of_nonneg_left hb hC.le
        _ ≤ 2*C*(ℓ+1/z) := by
          have h₁ : 0 ≤ C*ℓ := by positivity
          linarith only [h₁, show 2*C*(ℓ+1/z)=2*(C*ℓ)+C*(2/z) by ring]

theorem legendre_sum_cell_inverse (hβ : -1 < β) (n : ℕ) :
    legendreStep β n * (∑ m ∈ legendreInteriorVertices n, 1/legendreNode β n m) ≤
      3*(1+log ((n:ℝ)+1)) := by
  let h := legendreStep β n
  have hp : 0 < h := legendreStep_pos hβ n
  change h*(∑ m ∈ legendreInteriorVertices n, 1/legendreNode β n m) ≤ _
  rw [Finset.mul_sum]
  calc
    _ = ∑ m ∈ legendreInteriorVertices n, 1/((m.val:ℝ)+legendreShift β) := by
      apply Finset.sum_congr rfl
      intro m _
      have hn : 0 < (m.val:ℝ)+legendreShift β := by positivity [legendreShift_pos hβ]
      rw [legendreNode]
      change h*(1/(((m.val:ℝ)+legendreShift β)*h)) = _
      field_simp [hp.ne',hn.ne']
    _ ≤ ∑ m : Fin (n+1), 1/((m.val:ℝ)+legendreShift β) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun m _ _ =>
        one_div_nonneg.mpr (by positivity [legendreShift_pos hβ]))
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => 1/((m:ℝ)+legendreShift β))]
      simpa only [Nat.cast_add,Nat.cast_one] using legendre_harmonic_sum hβ (n+1)

theorem legendre_diagonal_cell_sum {β : ℝ} (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let t := legendreNode β n i
      let h := legendreStep β n
      let ℓ := legendreLog t
      t ≤ π/2 →
      h^3 * (∑ m ∈ legendreInteriorVertices n,
        |legendreSample β n i m| *
          (|legendreSample β n i m| +legendreCellSecondMax β n i m)) ≤
        C*ℓ*h^2*log ((n:ℝ)+1) := by
  obtain ⟨B,hB,hB'⟩ := legendre_sample_and_cellMax_bounds hβ
  obtain ⟨D,hD,hD'⟩ := legendreLog_node_bound hβ
  let M := (4*π/3)*D+3*(D+1)
  let C := 3*B^2*M
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n i
  dsimp only
  intro ht
  by_cases hn : n = 0
  · subst n
    simp [legendreInteriorVertices]
  let t := legendreNode β n i
  let ℓ := legendreLog t
  let h := legendreStep β n
  let H := legendreInteriorVertices n
  let L := log ((n:ℝ)+1)
  have hh : 0 < h := legendreStep_pos hβ n
  have ht' := legendreNode_mem hβ i
  have hℓ₁ : 1 ≤ ℓ := legendreLog_ge_one ht'.1 ht'.2.le
  have hℓ : 0 ≤ ℓ := zero_le_one.trans hℓ₁
  have hn₀ : 0 < n := Nat.pos_of_ne_zero hn
  have hℓD : ℓ ≤ D*L := hD' n hn₀ i
  have hL : 0 ≤ L := log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨hψ,hcell⟩ := hB' n i ht
  have hterm (m : Fin (n+1)) (hm : m ∈ H) :
      |legendreSample β n i m| *(|legendreSample β n i m| +legendreCellSecondMax β n i m) ≤
        (3*B^2*ℓ) * (ℓ+1/legendreNode β n m) := by
    let z := legendreNode β n m
    have hz := legendreNode_mem hβ m
    have hz' : 0 ≤ 1/z := by positivity [hz.1]
    have h₁ := hψ m
    have h₂ := hcell m hm
    have hsum :
        |legendreSample β n i m| +legendreCellSecondMax β n i m ≤ 3*B*(ℓ+1/z) := by
      have h₃ : 0 ≤ B*(1/z) := by positivity
      linarith only [h₁,h₂,h₃,show 3*B*(ℓ+1/z) = B*ℓ+2*B*(ℓ+1/z)+B*(1/z) by ring]
    calc
      _ = (|legendreSample β n i m| + legendreCellSecondMax β n i m) *
          |legendreSample β n i m| := by ring
      _ ≤ (3*B*(ℓ+1/z))*(B*ℓ) := mul_le_mul hsum h₁
        (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hcard : (H.card:ℝ) ≤ (n:ℝ)+1 := by
    have hh' := Finset.card_le_univ H
    rw [Fintype.card_fin] at hh'
    exact_mod_cast hh'
  have hN : (3/4:ℝ)*((n:ℝ)+1) ≤ (n:ℝ)+2*legendreShift β := by
    have hv : (3/8:ℝ) ≤ legendreShift β := by
      unfold legendreShift center betaRight
      linarith only [hβ]
    linarith only [hv,Nat.cast_nonneg (α := ℝ) n]
  have hhN : h*((n:ℝ)+1) ≤ 4*π/3 := by
    have hh' := mul_le_mul_of_nonneg_right hN hh.le
    rw [legendreStep_mul hβ n] at hh'
    linarith only [hh']
  have hconst : h*(∑ _ ∈ H, ℓ) ≤ ((4*π/3)*D)*L := by
    have hbound : h*(H.card:ℝ) ≤ 4*π/3 :=
      (mul_le_mul_of_nonneg_left hcard hh.le).trans hhN
    simp only [Finset.sum_const,nsmul_eq_mul]
    calc
      _ = (h*(H.card:ℝ))*ℓ := by ring
      _ ≤ (4*π/3)*(D*L) := mul_le_mul hbound hℓD hℓ (by positivity)
      _ = _ := by ring
  have hinv := legendre_sum_cell_inverse hβ n
  change h*(∑ m ∈ H, 1/legendreNode β n m) ≤ 3*(1+L) at hinv
  have hscaled : h*(∑ m ∈ H, (ℓ+1/legendreNode β n m)) ≤ M*L := by
    rw [Finset.sum_add_distrib, mul_add]
    dsimp [M]
    have hL' : 1 ≤ D*L := hℓ₁.trans hℓD
    linarith only [hconst,hinv,hL']
  have hsum := Finset.sum_le_sum hterm
  calc
    _ ≤ h^3 * (∑ m ∈ H, (3*B^2*ℓ)*(ℓ+1/legendreNode β n m)) :=
      mul_le_mul_of_nonneg_left hsum (pow_nonneg hh.le _)
    _ = (3*B^2*ℓ*h^2)*(h*(∑ m ∈ H, (ℓ+1/legendreNode β n m))) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (3*B^2*ℓ*h^2)*(M*L) := mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = _ := by dsimp [C,L]; ring

end
end PersymmetricExtremals.Finite.CosineModel
