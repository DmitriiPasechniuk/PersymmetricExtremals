import PersymmetricExtremals.Finite.CosineLegendreDiagonalBounds
import PersymmetricExtremals.Finite.CosineLegendreBoundaryMass

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem kernel_abs_uniform_from_source_left :
    ∃ C > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) (π/2), ∀ s ∈ Icc (0:ℝ) π,
      |kernel s t| ≤ C*legendreLog t := by
  obtain ⟨B,hB,hB'⟩ := kernel_local_uniform_bounds
  refine ⟨B,hB,?_⟩
  intro t ht s hs
  obtain ⟨hl,hr⟩ := hB' t ht
  rcases le_total s t with h | h
  · rw [kernel_left h]
    have hb := (hl s ⟨hs.1,h⟩).1
    linarith only [hb,abs_nonneg (iteratedDeriv 2 (leftKernelBranch t) s),
      abs_nonneg (iteratedDeriv 3 (leftKernelBranch t) s)]
  · rw [kernel_right h]
    have h₀ : 0 < s := ht.1.trans_le h
    exact ((hr s ⟨h,hs.2⟩).1).trans
      (mul_le_mul_of_nonneg_left (legendreLog_antitoneOn ht.1 h₀ h) hB.le)

theorem legendre_cellMax_regions {β : ℝ} (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let t := legendreNode β n i
      t ≤ π/2 →
      ∀ m ∈ legendreInteriorVertices n,
        (m.val < i.val → legendreCell β n m ⊆ Icc 0 t ∧
          legendreCellSecondMax β n i m ≤ C*legendreLog t) ∧
        (i.val ≤ m.val →
          legendreCellSecondMax β n i m ≤ C/legendreNode β n m) := by
  obtain ⟨B,hB,hB'⟩ := kernelLocal_weightSecond_bounds
  let C := B*(π+2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : B ≤ C := by dsimp [C]; nlinarith only [pi_pos,hB,mul_nonneg hB.le pi_pos.le]
  have hBCπ : B*π ≤ C := by dsimp [C]; linarith only [hB]
  have hBC₂ : 2*B ≤ C := by dsimp [C]; nlinarith only [mul_nonneg hB.le pi_pos.le]
  refine ⟨C,hC,?_⟩
  intro n i
  dsimp only
  intro hi m hm
  obtain ⟨hm₀,hmₙ⟩ := (legendreInteriorVertices_mem m).mp hm
  let t := legendreNode β n i
  let z := legendreNode β n m
  have ht0 := legendreNode_mem hβ i
  have ht : t ∈ Ioc (0:ℝ) (π/2) := ⟨ht0.1,hi⟩
  have hz := legendreNode_mem hβ m
  have hkey := legendreBoundary_atNode hβ m i
  have hneq := legendreBoundary_ne_node hβ m i
  have hbound := @legendreInteriorCell_bounds β n hβ m hm₀ hmₙ
  have hL : 0 ≤ legendreLog t := zero_le_one.trans (legendreLog_ge_one ht0.1 ht0.2.le)
  constructor
  · intro hmi
    have hu : legendreBoundary β n (m.val+1) < t := by
      by_contra! h
      have hlt : t < legendreBoundary β n (m.val+1) := lt_of_le_of_ne h hneq.2.symm
      exact (Nat.not_le.mpr hmi) (hkey.2.mp hlt)
    have hsub : legendreCell β n m ⊆ Icc 0 t := by
      intro s hs
      exact ⟨(hbound hs).1.1.le,hs.2.trans hu.le⟩
    refine ⟨hsub,?_⟩
    have hex := (legendreCellSecondMax_spec hβ i m hm₀ hmₙ).1
    change legendreCellSecondMax β n i m ∈ _ ∪ _ at hex
    rcases hex with ⟨s,hs,he⟩ | ⟨s,hs,he⟩
    · rw [← he]
      exact ((hB' t ht).1 s ⟨(hbound hs.1).1.1,hs.2⟩).trans
        (mul_le_mul_of_nonneg_right hBC hL)
    · exact (not_lt_of_ge hs.2 (hs.1.2.trans_lt hu)).elim
  · intro hmi
    have hex := (legendreCellSecondMax_spec hβ i m hm₀ hmₙ).1
    change legendreCellSecondMax β n i m ∈ _ ∪ _ at hex
    rcases hex with ⟨s,hs,he⟩ | ⟨s,hs,he⟩
    · have hlt : legendreBoundary β n m.val < t :=
        lt_of_le_of_ne (hs.1.1.trans hs.2) hneq.1
      have heq : i = m := Fin.ext (le_antisymm hmi (hkey.1.mp hlt))
      have htz : t = z := congrArg (legendreNode β n) heq
      rw [← he]
      have h := ((hB' t ht).1 s ⟨(hbound hs.1).1.1,hs.2⟩).trans
        (mul_le_mul_of_nonneg_left (legendreLog_le_pi_div ht0.1) hB.le)
      calc
        _ ≤ B*(π/t) := h
        _ = (B*π)/z := by rw [htz]; ring
        _ ≤ _ := div_le_div_of_nonneg_right hBCπ hz.1.le
    · rw [← he]
      have h := (hB' t ht).2 s ⟨hs.2,(hbound hs.1).1.2⟩
      have hp : 0 < z/2 := div_pos hz.1 (by norm_num)
      calc
        _ ≤ B/s := h
        _ ≤ B/(z/2) := div_le_div_of_nonneg_left hB.le hp (hbound hs.1).2
        _ = (2*B)/z := by field_simp [hz.1.ne']
        _ ≤ _ := div_le_div_of_nonneg_right hBC₂ hz.1.le

theorem legendre_harmonic_cell_log {β : ℝ} (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n →
      legendreStep β n * (∑ m ∈ legendreInteriorVertices n, 1/legendreNode β n m) ≤
        C*log ((n:ℝ)+1) := by
  obtain ⟨D,hD,hD'⟩ := legendreLog_node_bound hβ
  refine ⟨3*(D+1),by positivity,?_⟩
  intro n hn
  have h := legendre_sum_cell_inverse hβ n
  have hD₁ := hD' n hn (0 : Fin (n+1))
  have hs := legendreNode_mem hβ (0 : Fin (n+1))
  have hD₂ := legendreLog_ge_one hs.1 hs.2.le
  refine h.trans ?_
  linarith only [hD₁,hD₂, show 3*(D+1)*log ((n:ℝ)+1) =
    3*D*log ((n:ℝ)+1)+3*log ((n:ℝ)+1) by ring]

/-- The two ranges in the pointwise diagonal sum estimate. -/
theorem legendre_diagonal_summand_regions {β : ℝ} (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ i : Fin (n+1),
      let t := legendreNode β n i
      let ℓ := legendreLog t
      t ≤ π/2 → ∀ m ∈ legendreInteriorVertices n,
        let z := legendreNode β n m
        let S := |kernel z t| *(|kernel z t|+legendreCellSecondMax β n i m)
        (m.val < i.val → S ≤ C*ℓ^2) ∧
        (i.val ≤ m.val → S ≤ C*ℓ*(log ((n:ℝ)+1)+1/z)) := by
  obtain ⟨B,hB,hB'⟩ := kernel_abs_uniform_from_source_left
  obtain ⟨M,hM,hM'⟩ := legendre_cellMax_regions hβ
  obtain ⟨D,hD,hD'⟩ := legendreLog_node_bound hβ
  let C := B*(B+M)+B*(B*D+M)
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : B*(B+M) ≤ C := by
    dsimp only [C]
    apply le_add_of_nonneg_right
    positivity
  have hR₁ : B*(B*D) ≤ C := by
    dsimp only [C]
    have hl : 0 ≤ B*(B+M) := by positivity
    have hr : 0 ≤ B*M := by positivity
    linarith only [hl,hr,show B*(B*D+M)=B*(B*D)+B*M by ring]
  have hR₂ : B*M ≤ C := by
    dsimp only [C]
    have hl : 0 ≤ B*(B+M) := by positivity
    have hr : 0 ≤ B*(B*D) := by positivity
    linarith only [hl,hr,show B*(B*D+M)=B*(B*D)+B*M by ring]
  refine ⟨C,hC,?_⟩
  intro n hn i
  dsimp only
  intro hi m hm
  let t := legendreNode β n i
  let ℓ := legendreLog t
  let z := legendreNode β n m
  have ht := legendreNode_mem hβ i
  have hz := legendreNode_mem hβ m
  have hℓ : 0 ≤ ℓ := zero_le_one.trans (legendreLog_ge_one ht.1 ht.2.le)
  have hlog : 0 ≤ log ((n:ℝ)+1) :=
    log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
  obtain ⟨hm₀,hmₙ⟩ := (legendreInteriorVertices_mem m).mp hm
  have hMax₀ : 0 ≤ legendreCellSecondMax β n i m := by
    rcases (legendreCellSecondMax_spec hβ i m hm₀ hmₙ).1 with ⟨s,_,he⟩ | ⟨s,_,he⟩
    · rw [← he]; exact abs_nonneg _
    · rw [← he]; exact abs_nonneg _
  have hsum : 0 ≤ |kernel z t|+legendreCellSecondMax β n i m :=
    add_nonneg (abs_nonneg _) hMax₀
  have hk : |kernel z t| ≤ B*ℓ := hB' t ⟨ht.1,hi⟩ z ⟨hz.1.le,hz.2.le⟩
  constructor
  · intro hmi
    have hmax := ((hM' n i hi m hm).1 hmi).2
    calc
      _ ≤ (B*ℓ)*(B*ℓ+M*ℓ) :=
        mul_le_mul hk (add_le_add hk hmax) hsum (mul_nonneg hB.le hℓ)
      _ = (B*(B+M))*ℓ^2 := by ring
      _ ≤ C*ℓ^2 := mul_le_mul_of_nonneg_right hL (sq_nonneg _)
  · intro hmi
    have hmax := (hM' n i hi m hm).2 hmi
    have hk' : |kernel z t| ≤ B*D*log ((n:ℝ)+1) := by
      calc
        _ ≤ B*ℓ := hk
        _ ≤ B*(D*log ((n:ℝ)+1)) := mul_le_mul_of_nonneg_left (hD' n hn i) hB.le
        _ = _ := by ring
    calc
      _ ≤ (B*ℓ)*(B*D*log ((n:ℝ)+1)+M/z) :=
        mul_le_mul hk (add_le_add hk' hmax) hsum (mul_nonneg hB.le hℓ)
      _ = ℓ*(B*(B*D)*log ((n:ℝ)+1)+(B*M)*(1/z)) := by ring
      _ ≤ ℓ*(C*log ((n:ℝ)+1)+C*(1/z)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right hR₁ hlog)
          (mul_le_mul_of_nonneg_right hR₂ (one_div_nonneg.mpr hz.1.le))) hℓ
      _ = _ := by ring

end
end PersymmetricExtremals.Finite.CosineModel
