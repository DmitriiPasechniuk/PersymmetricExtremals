import PersymmetricExtremals.Finite.CosineGroundSquareBounds
import PersymmetricExtremals.Finite.CosineGroundRatioBounds
import Mathlib.Data.Fintype.Order

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set Chains
noncomputable section

variable {γ d : ℝ}

/-- All-size ground-state growth and adjacent ratios in the concrete cosine chain. -/
theorem cosine_uniform_ground (hγ : 0<γ) (hd : 0<d) :
    ∃ K > (0:ℝ),
      (∀ n : ℕ, ∀ m : Fin (n+1), (m.val:ℝ)≤((n:ℝ)+1)/2+2 →
        K⁻¹*((m.val:ℝ)+1)^γ≤ground n γ d hγ hd m ∧
        ground n γ d hγ hd m≤K*((m.val:ℝ)+1)^γ) ∧
      (∀ n : ℕ, ∀ j : Fin n, (j.val:ℝ)≤((n:ℝ)+1)/2+2 →
        |ground n γ d hγ hd j.succ/ground n γ d hγ hd j.castSucc-1|≤K/((j.val:ℝ)+1)) := by
  obtain ⟨a,b,ha,hb,n₁,hSquare⟩ := cosine_bulk_ground_square_bounds hγ hd
  obtain ⟨A,hA,n₂,hRatio⟩ := cosine_bulk_ground_ratio_bounds hγ hd
  let N := max n₁ n₂
  let u (n : ℕ) := ground n γ d hγ hd
  let w (m : ℕ) := ((m:ℝ)+1)^γ
  let F (p : Σ n : Fin N, Fin (n.val+1)) : ℝ :=
    w p.2.val/u p.1.val p.2+u p.1.val p.2/w p.2.val
  let G (p : Σ n : Fin N, Fin n.val) : ℝ :=
    ((p.2.val:ℝ)+1)*|u p.1.val p.2.succ/u p.1.val p.2.castSucc-1|
  obtain ⟨D,hD⟩ := _root_.Finite.bddAbove_range F
  obtain ⟨E,hE⟩ := _root_.Finite.bddAbove_range G
  let K := 2+sqrt b+(sqrt a)⁻¹+A+sqrt b*w 1+|D|+|E|
  have hpos (n : ℕ) (i : Fin (n+1)) : 0<u n i := groundState_pos _ _ i
  have hw (m : ℕ) : 0<w m := rpow_pos_of_pos (by positivity) _
  have hwp (m : ℕ) : (w m)^2=((m:ℝ)+1)^(2*γ) := by
    dsimp only [w]
    rw [mul_comm (2:ℝ) γ,rpow_mul (by positivity),rpow_two]
  have hInv : 0≤(sqrt a)⁻¹ := inv_nonneg.mpr (sqrt_nonneg _)
  have hs : 0≤sqrt b*w 1 := mul_nonneg (sqrt_nonneg _) (hw 1).le
  have hK : 0<K := by dsimp only [K]; positivity
  have hK₁ : sqrt b≤K := by dsimp only [K]; linarith only [hInv,hA,hs,abs_nonneg D,abs_nonneg E]
  have hK₂ : (sqrt a)⁻¹≤K := by
    dsimp only [K]
    linarith only [sqrt_nonneg b,hA,hs,abs_nonneg D,abs_nonneg E]
  have hInvA : K⁻¹≤sqrt a := by
    rw [← one_div] at hK₂ ⊢
    exact (div_le_iff₀ hK).mpr (by simpa only [mul_comm] using (div_le_iff₀ (sqrt_pos_of_pos ha)).mp hK₂)
  have hGrowth (n : ℕ) (hn : N≤n) (m : Fin (n+1)) (hm : (m.val:ℝ)≤((n:ℝ)+1)/2+2) :
      sqrt a*w m.val≤u n m ∧ u n m≤sqrt b*w m.val := by
    obtain ⟨hlo,hhi⟩ := hSquare n ((le_max_left _ _).trans hn) m hm
    have hL : (sqrt a*w m.val)^2≤(u n m)^2 := by
      rw [mul_pow,sq_sqrt ha.le,hwp]
      exact hlo
    have hU : (u n m)^2≤(sqrt b*w m.val)^2 := by
      rw [mul_pow,sq_sqrt hb.le,hwp]
      exact hhi
    exact ⟨(sq_le_sq₀ (by positivity) (hpos _ _).le).mp hL,
      (sq_le_sq₀ (hpos _ _).le (by positivity)).mp hU⟩
  refine ⟨K,hK,?_,?_⟩
  · intro n m hm
    by_cases hn : N≤n
    · obtain ⟨hl,hu⟩ := hGrowth n hn m hm
      exact ⟨(mul_le_mul_of_nonneg_right hInvA (hw _).le).trans hl,
        hu.trans (mul_le_mul_of_nonneg_right hK₁ (hw _).le)⟩
    · let p : Σ n : Fin N, Fin (n.val+1) := ⟨⟨n,lt_of_not_ge hn⟩,m⟩
      have hp : F p≤D := hD ⟨p,rfl⟩
      have hDK : D≤K := (le_abs_self _).trans (by
        dsimp only [K]
        linarith only [sqrt_nonneg b,hInv,hA,hs,abs_nonneg E])
      have H : w m.val/u n m+u n m/w m.val≤K := hp.trans hDK
      have h₁ : w m.val/u n m≤K := (le_add_of_nonneg_right (div_nonneg (hpos n m).le (hw _).le)).trans H
      have h₂ : u n m/w m.val≤K := (le_add_of_nonneg_left (div_nonneg (hw _).le (hpos n m).le)).trans H
      have hlo : w m.val/K≤u n m := (div_le_iff₀ hK).mpr
        (by simpa only [mul_comm] using (div_le_iff₀ (hpos n m)).mp h₁)
      exact ⟨by simpa only [w,div_eq_inv_mul] using hlo,(div_le_iff₀ (hw _)).mp h₂⟩
  · intro n j hj
    by_cases hn : N≤n
    · by_cases hj₀ : j.val=0
      · have hJ : j.castSucc=0 := Fin.ext hj₀
        have hU : u n 0=1 := groundState_first _ _
        have hJ₁ : j.succ.val=1 := by simp only [Fin.val_succ,hj₀,Nat.zero_add]
        have hj₁ : (j.succ.val:ℝ)≤((n:ℝ)+1)/2+2 := by
          rw [hJ₁,Nat.cast_one]
          linarith only [Nat.cast_nonneg (α := ℝ) n]
        have hB : u n j.succ≤sqrt b*w 1 := by rw [← hJ₁]; exact (hGrowth n hn j.succ hj₁).2
        change |u n j.succ/u n j.castSucc-1|≤K/((j.val:ℝ)+1)
        rw [hJ,hU,div_one,hj₀,Nat.cast_zero,zero_add,div_one]
        calc
          _ ≤ u n j.succ+1 := by
            simpa only [abs_of_nonneg (hpos _ _).le,abs_one] using abs_sub (u n j.succ) 1
          _ ≤ _ := by dsimp only [K]; linarith only [hB,sqrt_nonneg b,hInv,hA,abs_nonneg D,abs_nonneg E]
      · have hB := hRatio n ((le_max_right _ _).trans hn) j (by omega) hj
        exact hB.trans (div_le_div_of_nonneg_right (by
          dsimp only [K]
          linarith only [sqrt_nonneg b,hInv,hs,abs_nonneg D,abs_nonneg E]) (by positivity))
    · let p : Σ n : Fin N, Fin n.val := ⟨⟨n,lt_of_not_ge hn⟩,j⟩
      have hp : G p≤E := hE ⟨p,rfl⟩
      have hEK : E≤K := (le_abs_self _).trans (by
        dsimp only [K]
        linarith only [sqrt_nonneg b,hInv,hA,hs,abs_nonneg D])
      change |u n j.succ/u n j.castSucc-1|≤K/((j.val:ℝ)+1)
      apply (le_div_iff₀ (by positivity)).mpr
      have H : ((j.val:ℝ)+1)*|u n j.succ/u n j.castSucc-1|≤K := hp.trans hEK
      rw [mul_comm ((j.val:ℝ)+1)] at H
      exact H

end
end PersymmetricExtremals.Finite.CosineModel
