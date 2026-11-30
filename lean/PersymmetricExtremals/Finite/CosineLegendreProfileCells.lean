import PersymmetricExtremals.Finite.CosineLegendreDiagonalBounds
import PersymmetricExtremals.Finite.CosineLegendreProfileSums
import PersymmetricExtremals.Chains.SineContinuum.LegendreProfileJets
import PersymmetricExtremals.Chains.SineContinuum.MidpointQuadrature

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory
open Chains.SineContinuum Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem legendreCell_profile_edge_bounds (hβ : -1 < β) (m : Fin (n+1))
    (hm₀ : 0 < m.val) (hmₙ : m.val < n) {s : ℝ} (hs : s ∈ legendreCell β n m) :
    let h := legendreStep β n
    ((m.val:ℝ)+1)*h/4 ≤ s ∧ (((n:ℝ)+1)-(m.val:ℝ))*h/4 ≤ π-s := by
  dsimp only
  let h := legendreStep β n
  let v := legendreShift β
  let a := legendreBoundary β n m.val
  let b := legendreBoundary β n (m.val+1)
  let z := legendreNode β n m
  have hh := legendreStep_pos hβ n
  have hv := legendreShift_pos hβ
  have hp := legendreStep_mul hβ n
  obtain ⟨hlen,hmid⟩ := legendreCell_center_length m hm₀ hmₙ
  change b-a=h at hlen
  change (b+a)/2=z at hmid
  change a ≤ s ∧ s ≤ b at hs
  have hb : b=z+h/2 := by linarith only [hlen,hmid]
  have ha : a=z-h/2 := by linarith only [hlen,hmid]
  have hz : z=((m.val:ℝ)+v)*h := rfl
  have hm₀' : (1:ℝ) ≤ m.val := by exact_mod_cast hm₀
  have hmₙ' : (m.val:ℝ)+1 ≤ n := by exact_mod_cast hmₙ
  constructor
  · calc
      _ = (((m.val:ℝ)+1)/4)*h := by ring
      _ ≤ ((m.val:ℝ)+v-1/2)*h :=
        mul_le_mul_of_nonneg_right (by linarith only [hm₀',hv]) hh.le
      _ = a := by rw [ha,hz]; ring
      _ ≤ s := hs.1
  · calc
      _ = (((n:ℝ)+1-(m.val:ℝ))/4)*h := by ring
      _ ≤ ((n:ℝ)-(m.val:ℝ)+v-1/2)*h :=
        mul_le_mul_of_nonneg_right (by linarith only [hmₙ',hv]) hh.le
      _ = π-b := by rw [← hp,hb,hz]; ring
      _ ≤ π-s := sub_le_sub_left hs.2 _

theorem legendreProfile_cell_midpoint_bound :
    ∃ C > (0:ℝ), ∀ {β : ℝ} (_hβ : -1 < β) (n : ℕ) (m : Fin (n+1)),
      0 < m.val → m.val < n →
      let h := legendreStep β n
      let a := legendreBoundary β n m.val
      let b := legendreBoundary β n (m.val+1)
      let r := min ((m.val:ℝ)+1) ((n:ℝ)+1-(m.val:ℝ))
      |(∫ s in a..b, (angularDensity s)^2)-h*(legendreProfile β n m)^2| ≤
        C*h^3*(legendreLog (r*h))^2 := by
  obtain ⟨D,hD,hD'⟩ := angularDensity_bounds
  let K := 1+log 4
  have hK : 0 < K := add_pos_of_pos_of_nonneg one_pos (log_nonneg (by norm_num))
  refine ⟨D*K^2/24,by positivity,?_⟩
  intro β hβ n m hm₀ hmₙ
  dsimp only
  let h := legendreStep β n
  let a := legendreBoundary β n m.val
  let b := legendreBoundary β n (m.val+1)
  let z := legendreNode β n m
  let r := min ((m.val:ℝ)+1) ((n:ℝ)+1-(m.val:ℝ))
  let u := r*h
  let F (s : ℝ) := (angularDensity s)^2
  have hh := legendreStep_pos hβ n
  have hz := legendreNode_mem hβ m
  have hmₙ' : (m.val:ℝ)+1 ≤ n := by exact_mod_cast hmₙ
  have hr : 0 < r := lt_min (by positivity) (by linarith only [hmₙ'])
  have hu : 0 < u := mul_pos hr hh
  have hp : u ≤ π := by
    calc
      _ ≤ ((m.val:ℝ)+1)*h := mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le
      _ ≤ ((n:ℝ)+2*legendreShift β)*h :=
        mul_le_mul_of_nonneg_right (by linarith only [hmₙ',legendreShift_pos hβ]) hh.le
      _ = π := legendreStep_mul hβ n
  have h₄ : legendreLog (u/4) ≤ K*legendreLog u := legendreLog_div_four_le hu hp
  have hf (s : ℝ) (hs : s ∈ Icc a b) : ContDiffAt ℝ 2 F s := by
    have hs' := (legendreInteriorCell_bounds hβ m hm₀ hmₙ hs).1
    have h := angularDensity_contDiffOn_three.contDiffAt (isOpen_Ioo.mem_nhds hs')
    exact (h.of_le (by norm_num)).pow 2
  have hF (s : ℝ) (hs : s ∈ Icc a b) : |iteratedDeriv 2 F s| ≤ D*(K*legendreLog u)^2 := by
    have hs0 := (legendreInteriorCell_bounds hβ m hm₀ hmₙ hs).1
    have hs₁ := legendreCell_profile_edge_bounds hβ m hm₀ hmₙ hs
    have he : u/4 ≤ s := by
      refine (div_le_div_of_nonneg_right ?_ (by norm_num)).trans hs₁.1
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le
    have he' : u/4 ≤ π-s := by
      refine (div_le_div_of_nonneg_right ?_ (by norm_num)).trans hs₁.2
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le
    have hlocal {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (π/2)) (hlo : u/4 ≤ x) :
        |iteratedDeriv 2 F x| ≤ D*(K*legendreLog u)^2 := by
      refine ((hD' x hx).2).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
      have hl := legendreLog_antitoneOn (div_pos hu (by norm_num)) hx.1 hlo
      apply pow_le_pow_left₀ _ (hl.trans h₄)
      exact zero_le_one.trans (legendreLog_ge_one hx.1 (by linarith only [hx.2,pi_pos]))
    by_cases hs' : s ≤ π/2
    · exact hlocal ⟨hs0.1,hs'⟩ he
    · have hsym : iteratedDeriv 2 F (π-s)=iteratedDeriv 2 F s :=
        angularDensity_sq_second_reflection s
      rw [← hsym]
      exact hlocal ⟨sub_pos.mpr hs0.2,by linarith only [lt_of_not_ge hs']⟩ he'
  obtain ⟨hlen,hmid⟩ := legendreCell_center_length m hm₀ hmₙ
  change b-a=h at hlen
  have hmid' : (a+b)/2=z := by change (b+a)/2=z at hmid; linarith only [hmid]
  have hab : a ≤ b := by linarith only [hlen,hh]
  have H := Chains.SineContinuum.midpoint_rule_error hab hf hF
  rw [hlen,hmid'] at H
  have he : legendreProfile β n m=angularDensity z := by
    unfold legendreProfile
    change sineDensity (z/π)=angularDensity z
    have hs : z/π ∈ Ioo (0:ℝ) 1 := ⟨div_pos hz.1 pi_pos,(div_lt_one pi_pos).mpr hz.2⟩
    rw [sineDensity_eq_angularDensity hs,show π*(z/π)=z by field_simp [pi_ne_zero]]
  rw [he]
  refine H.trans_eq ?_
  ring

end
end PersymmetricExtremals.Finite.CosineModel
