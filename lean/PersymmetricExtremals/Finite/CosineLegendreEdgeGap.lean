import PersymmetricExtremals.Finite.CosineLegendreEdgeEstimate

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

def legendreEdgeRatio (β : ℝ) (n : ℕ) (m : Fin n) : ℝ :=
  sin ((legendreShift β-1/2)*legendreStep β n)^2 / sin (legendreEdge β n m)^2

theorem legendreEdge_ratio_bounds (hβ : -1 < β) :
    ∃ δ > (0:ℝ), ∀ n : ℕ, ∀ m : Fin n,
      let h := legendreStep β n
      let v := legendreShift β
      let x := legendreEdge β n m
      let r := legendreEdgeRatio β n m
      0 ≤ r ∧
        r ≤ sin (|v-1/2| *h)^2/sin ((v+1/2)*h)^2 ∧
        sin (|v-1/2| *h)^2/sin ((v+1/2)*h)^2 ≤ 1-δ ∧
        r ≤ (v-1/2)^2*h^2/sin x^2 := by
  let v := legendreShift β
  let q := min (2*v) 1
  let D := (2/π)*q
  let δ := D^2/(v+1/2)^2
  have hv := legendreShift_pos hβ
  have hq : 0 < q := lt_min (by positivity) one_pos
  have hD : 0 < D := by dsimp [D]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro n m
  dsimp only
  let h := legendreStep β n
  let a := (v+1/2)*h
  let b := (v-1/2)*h
  let x := legendreEdge β n m
  let z := sin x
  have hh := legendreStep_pos hβ n
  have hπ := legendreStep_mul hβ n
  change ((n:ℝ)+2*v)*h = π at hπ
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := m.isLt; omega)
  have hm : (m.val:ℝ)+1 ≤ n := by exact_mod_cast m.isLt
  have hx : x=((m.val:ℝ)+v+1/2)*h := rfl
  have ha : 0 < a := by dsimp [a]; positivity
  have hleft : a ≤ x := by
    rw [hx]
    exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) m.val]) hh.le
  have hright : a ≤ π-x := by
    rw [hx,← hπ,← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hm]) hh.le
  have ha' : a ≤ π/2 := by linarith only [hleft,hright]
  have hx' : x < π := by linarith only [hright,ha]
  have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith only [ha',pi_pos])
  have hz : 0 < z := sin_pos_of_pos_of_lt_pi (ha.trans_le hleft) hx'
  have hsz : sin a ≤ z := by
    change sin a ≤ sin x
    by_cases hxₘ : x ≤ π/2
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ha,pi_pos]) hxₘ hleft
    · rw [← sin_pi_sub x]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ha,pi_pos])
        (by linarith only [lt_of_not_ge hxₘ]) hright
  have hsin (s : ℝ) (hs : q*h ≤ s) (hs' : q*h ≤ π-s) : D*h ≤ sin s := by
    have hlo : 0 ≤ s := (mul_nonneg hq.le hh.le).trans hs
    have hhi : s ≤ π := by linarith only [hs',mul_nonneg hq.le hh.le]
    calc
      D*h = (2/π)*(q*h) := by dsimp [D]; ring
      _ ≤ (2/π)*min s (π-s) := mul_le_mul_of_nonneg_left (le_min hs hs') (by positivity)
      _ ≤ _ := linear_lower_sin ⟨hlo,hhi⟩
  have hsin₁ : D*h ≤ sin (2*v*h) := by
    apply hsin
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le
    · rw [← hπ,← sub_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [min_le_right (2*v) (1:ℝ),hn]) hh.le
  have hsin₂ : D*h ≤ sin h := by
    apply hsin
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right (2*v) (1:ℝ)) hh.le
    · rw [show π-h=((n:ℝ)+2*v-1)*h by rw [← hπ]; ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [min_le_left (2*v) (1:ℝ),hn]) hh.le
  have hdiff : sin a^2 - sin b^2 = sin (2*v*h)*sin h := by
    have e₁ : (2*a+2*b)/2=2*v*h := by dsimp [a,b]; ring
    have e₂ : (2*a-2*b)/2=h := by dsimp [a,b]; ring
    have he := cos_sub_cos (2*a) (2*b)
    rw [e₁,e₂] at he
    linarith only [he,sin_sq_eq_half_sub a,sin_sq_eq_half_sub b]
  have hAbs : sin (|v-1/2| *h)^2=sin b^2 := by
    by_cases hs : 0 ≤ v-1/2
    · rw [abs_of_nonneg hs]
    · rw [abs_of_neg (lt_of_not_ge hs),neg_mul,sin_neg,neg_sq]
  have hδa : δ*sin a^2 ≤ (D*h)^2 := by
    have hb := pow_le_pow_left₀ hs.le (sin_le ha.le) 2
    calc
      _ ≤ δ*a^2 := mul_le_mul_of_nonneg_left hb hδ.le
      _ = _ := by
        change D^2/(v+1/2)^2*(((v+1/2)*h)^2) = (D*h)^2
        rw [mul_pow (v+1/2) h,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 (by positivity))]
        ring
  have hδ' : δ*sin a^2 ≤ sin a^2 - sin b^2 := by
    rw [hdiff]
    exact hδa.trans (by
      rw [pow_two]
      exact mul_le_mul hsin₁ hsin₂ (by positivity) ((by positivity : 0 ≤ D*h).trans hsin₁))
  change 0 ≤ sin b^2/z^2 ∧ sin b^2/z^2 ≤ _ ∧ _ ∧ sin b^2/z^2 ≤ _
  rw [hAbs]
  refine ⟨by positivity,div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hs)
    (pow_le_pow_left₀ hs.le hsz 2),?_,?_⟩
  · exact (div_le_iff₀ (sq_pos_of_pos hs)).mpr (by nlinarith only [hδ'])
  · have hs' : sin b^2 ≤ b^2 := sin_sq_le_sq
    rw [show (v-1/2)^2*h^2=b^2 by dsimp [b]; ring]
    exact div_le_div_of_nonneg_right hs' (sq_nonneg _)

end
end PersymmetricExtremals.Finite.CosineModel
