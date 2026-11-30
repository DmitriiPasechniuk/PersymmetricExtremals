import PersymmetricExtremals.Finite.ArticleEnergyOrder
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace PersymmetricExtremals

open Real Filter Asymptotics
noncomputable section

theorem shiftedSize_cube_error (β : ℝ) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0<n →
      |shiftedSize β n^3-(n:ℝ)^3| ≤ C*(n:ℝ)^2 := by
  let d := (β+1/2)/2
  let C := 3*|d|+3*d^2+|d|^3+1
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n hn
  let k := (n:ℝ)
  have hk : 1≤k := by dsimp only [k]; exact_mod_cast (show 1≤n from hn)
  have hk₀ : 0≤k := zero_le_one.trans hk
  have hk₂ : k≤k^2 := by
    have h := mul_le_mul_of_nonneg_right hk hk₀
    nlinarith only [h]
  have hd₂ : 0≤d^2 := sq_nonneg d
  have he : shiftedSize β n^3-k^3=3*d*k^2+3*d^2*k+d^3 := by
    change (k+d)^3-k^3=_
    ring
  change |shiftedSize β n^3-k^3|≤C*k^2
  rw [he]
  calc
    _ ≤ |3*d*k^2|+|3*d^2*k|+|d^3| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = 3*|d| *k^2+3*d^2*k+|d|^3 := by
      simp only [abs_mul,abs_pow,abs_of_nonneg hk₀,abs_of_nonneg (sq_nonneg k),
        abs_of_nonneg hd₂,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    _ ≤ 3*|d| *k^2+3*d^2*k^2+|d|^3*k^2 := by
      have hs : 1 ≤ k^2 := one_le_pow₀ hk
      have hu := mul_le_mul_of_nonneg_left hs (show 0≤|d|^3 by positivity)
      have hv := mul_le_mul_of_nonneg_left hk₂ (show 0≤3*d^2 by positivity)
      nlinarith only [hu,hv]
    _ ≤ _ := by dsimp only [C]; nlinarith only [sq_nonneg k]

theorem shiftedSize_cube_relative_error (β : ℝ) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0<n →
      |shiftedSize β n^3/(n:ℝ)^3-1| ≤ C/(n:ℝ) := by
  obtain ⟨C,hC,hC'⟩ := shiftedSize_cube_error β
  refine ⟨C,hC,?_⟩
  intro n hn
  let k := (n:ℝ)
  have hk : 0<k := by dsimp only [k]; exact_mod_cast hn
  let N := shiftedSize β n
  have hk' : 0<k^3 := pow_pos hk _
  change |N^3/k^3-1|≤C/k
  rw [show N^3/k^3-1=(N^3-k^3)/k^3 by field_simp [hk.ne'],abs_div,abs_of_pos hk']
  calc
    _ ≤ (C*k^2)/k^3 := div_le_div_of_nonneg_right (hC' n hn) hk'.le
    _ = _ := by field_simp [hk.ne']

theorem shiftedSize_neg_half_cube (n : ℕ) : shiftedSize (-1/2) n^3=(n:ℝ)^3 := by
  unfold shiftedSize
  ring

theorem shiftedSize_pos_half_cube_gap (n : ℕ) :
    (3/2)*(n:ℝ)^2 ≤ shiftedSize (1/2) n^3-(n:ℝ)^3 := by
  unfold shiftedSize
  nlinarith only [Nat.cast_nonneg (α := ℝ) n]

theorem shiftedSize_pos_half_not_refined :
    ¬ (fun n : ℕ => shiftedSize (1/2) n^3-(n:ℝ)^3) =O[atTop]
        (fun n : ℕ => (n:ℝ)*log (n:ℝ)) := by
  intro H
  obtain ⟨C,hC⟩ := H.bound
  let D := |C|+1
  have hD : 0<D := add_pos_of_nonneg_of_pos (abs_nonneg C) one_pos
  have hCD : C≤D := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  have hlog := Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hsmall := hlog.bound (show 0<1/D by positivity)
  have he : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hC,hsmall,eventually_ge_atTop (1:ℕ)] with n hn₁ hn₂ hn₃
    let k := (n:ℝ)
    have hk : 1≤k := by dsimp only [k]; exact_mod_cast hn₃
    have hk₀ : 0<k := one_pos.trans_le hk
    have hl : 0≤log k := log_nonneg hk
    change ‖shiftedSize (1/2) n^3-k^3‖ ≤ C*‖k*log k‖ at hn₁
    change ‖log k‖ ≤ (1/D)*‖k‖ at hn₂
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hk₀.le hl)] at hn₁
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hl,abs_of_pos hk₀] at hn₂
    have hDlog : D*log k≤k := by
      have h := mul_le_mul_of_nonneg_left hn₂ hD.le
      calc
        _ ≤ D*((1/D)*k) := h
        _ = _ := by field_simp [hD.ne']
    have hlower : (3/2)*k^2 ≤ ‖shiftedSize (1/2) n^3-k^3‖ := by
      rw [Real.norm_eq_abs]
      exact (shiftedSize_pos_half_cube_gap n).trans (le_abs_self _)
    have hUpper : C*(k*log k)≤k^2 := by
      calc
        _ ≤ D*(k*log k) := mul_le_mul_of_nonneg_right hCD (mul_nonneg hk₀.le hl)
        _ = k*(D*log k) := by ring
        _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hDlog hk₀.le
    have hh := (hlower.trans hn₁).trans hUpper
    nlinarith only [hh,sq_pos_of_pos hk₀]
  exact he.exists.elim (fun _ h => h)

end
end PersymmetricExtremals
