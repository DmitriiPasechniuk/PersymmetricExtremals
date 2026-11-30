import PersymmetricExtremals.Chains.SineContinuum.CuspFastTail
import PersymmetricExtremals.Chains.SineContinuum.CuspConstantValues
import PersymmetricExtremals.Chains.SineContinuum.CuspDirichlet

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Finset
open scoped Real

noncomputable section

/-- A term of the fast series with printed index `n ≥ 11` is at most
`(64·11/(10π)) n² e^{-πn}`. The proof uses the elementary bound `|a_n| ≤ 2n³`. -/
theorem cuspFastTerm_majorant {n : ℕ} (hn : 11 ≤ n) :
    ‖64*cuspCoefficient n*((Real.exp (-π*(n:ℝ))*cuspFastBracket n : ℝ) : ℂ)‖ ≤
      (64*11/(10*π))*(n:ℝ)^2*Real.exp (-π*(n:ℝ)) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hA := cuspCoefficient_le_two_cube n
  have hB := cuspFastBracket_le hn
  have hW : 0 ≤ Real.exp (-π*(n:ℝ))*cuspFastBracket n :=
    mul_nonneg (Real.exp_pos _).le (cuspFastBracket_nonneg n)
  rw [norm_mul, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_nonneg hW]
  calc
    _ ≤ 64*(2*(n:ℝ)^3)*(Real.exp (-π*(n:ℝ))*(11/(20*π*n))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num))
        (mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le) hW (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero, hn0.ne']; ring

/-- The omitted terms of the five-term fast series, as the error of the truncation at
the normalized Mellin value, are at most the printed majorant. -/
theorem cSin_fast_tail_majorant :
    ‖(cSin:ℂ) - (1/4 + ∑ k ∈ range 5, cuspFastSummand k)‖ ≤
      (64*11/(10*π)) * ∑' k : ℕ, (11+2*(k:ℝ))^2*Real.exp (-π*(11+2*(k:ℝ))) := by
  let B (k : ℕ) := (64*11/(10*π))*(11+2*(k:ℝ))^2*Real.exp (-π*(11+2*(k:ℝ)))
  have hsum : Summable B := by
    have hinj : Function.Injective (fun k : ℕ => 11+2*k) := by
      intro x y h
      change 11+2*x = 11+2*y at h
      omega
    have hs := ((Real.summable_pow_mul_exp_neg_nat_mul 2 Real.pi_pos).comp_injective hinj).mul_left
      (64*11/(10*π))
    simpa [B, Function.comp_def, Nat.cast_add, Nat.cast_mul, ← mul_assoc] using hs
  have tail (k : ℕ) : ‖cuspFastSummand (k+5)‖ ≤ B k := by
    have h : ‖cuspFastSummand (k+5)‖ ≤
        (64*11/(10*π))*((2*(k+5)+1 : ℕ):ℝ)^2*Real.exp (-π*((2*(k+5)+1 : ℕ):ℝ)) :=
      cuspFastTerm_majorant (by omega)
    have hnr : ((2*(k+5)+1 : ℕ) : ℝ) = 11 + 2*k := by push_cast; ring
    rw [hnr] at h
    exact h
  have hnorm : Summable (fun k : ℕ => ‖cuspFastSummand (k+5)‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) tail
  have h : HasSum cuspFastSummand (64*cuspM 2) := by
    refine (cuspM_two_fast_hasSum.mul_left 64).congr_fun fun k => ?_
    unfold cuspFastSummand
    simp only [mul_assoc]
  have heq : ((1/4+64*cuspM 2) - (1/4+∑ k ∈ range 5, cuspFastSummand k)) =
      ∑' k : ℕ, cuspFastSummand (k+5) := by
    have ha := h.summable.sum_add_tsum_nat_add 5
    rw [h.tsum_eq] at ha
    rw [← ha]
    ring
  rw [cSin_eq_fourth_add_mellin, heq]
  calc
    _ ≤ ∑' k, ‖cuspFastSummand (k+5)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, B k := hnorm.tsum_le_tsum tail hsum
    _ = _ := by dsimp only [B]; simp_rw [mul_assoc]; rw [tsum_mul_left]

/-- Both Dirichlet series converge absolutely on `Re s > 4`, by `|a_n| ≤ C n³`, and agree
there with the normalized Mellin transforms. -/
theorem cusp_dirichlet_absolute {s : ℂ} (hs : 4 < s.re) :
    Summable (fun n => ‖LSeries.term cuspCoefficient s n‖) ∧
    Summable (fun n => ‖LSeries.term cuspTwistedCoefficient s n‖) ∧
    HasSum (LSeries.term cuspCoefficient s) (cuspL s) ∧
    HasSum (LSeries.term cuspTwistedCoefficient s) (cuspLTwist s) :=
  ⟨summable_norm_iff.mpr (cuspL_hasSum_dirichlet hs).summable,
    summable_norm_iff.mpr (cuspLTwist_hasSum_dirichlet hs).summable,
    cuspL_hasSum_dirichlet hs, cuspLTwist_hasSum_dirichlet hs⟩

end
end PersymmetricExtremals.Chains.SineContinuum
