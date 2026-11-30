import PersymmetricExtremals.Chains.SineContinuum.CuspFastMellin
import PersymmetricExtremals.Chains.SineContinuum.CuspNumericalCoefficientBound

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Finset
open scoped Real

noncomputable section

/-- The Fourier terms are indexed by (k) with printed index (2k+1). -/
def cuspFastSummand (k : ℕ) : ℂ :=
  let n := 2*k+1
  64*cuspCoefficient n*((Real.exp (-π*(n:ℝ))*cuspFastBracket n : ℝ) : ℂ)

private theorem cuspFastSummand_tail_bound (k : ℕ) :
    ‖cuspFastSummand (k+5)‖ ≤ (64*11/(10*π))*(11+2*(k:ℝ))^2 *
        Real.exp (-π*(11+2*(k:ℝ))) := by
  let n := 2*(k+5)+1
  have hn : 11 ≤ n := by dsimp only [n]; omega
  have hnr : (n : ℝ) = 11 + 2 * k := by dsimp only [n]; push_cast; ring
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hA := cuspCoefficient_le_two_cube n
  have hB := cuspFastBracket_le hn
  have hW : 0 ≤ Real.exp (-π*(n:ℝ))*cuspFastBracket n :=
    mul_nonneg (Real.exp_pos _).le (cuspFastBracket_nonneg n)
  change ‖64*cuspCoefficient n*((Real.exp (-π*(n:ℝ))*cuspFastBracket n:ℝ):ℂ)‖ ≤ _
  rw [norm_mul, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_nonneg hW,
    ← hnr]
  calc
    _ ≤ 64*(2*(n:ℝ)^3)*(Real.exp (-π*(n:ℝ))*(11/(20*π*n))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num))
        (mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le) hW (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero, hn0.ne']; ring

/-- Elementary certified error for the five terms with printed odd index at
most nine, expressed at the normalized Mellin value. -/
theorem cuspFastSummand_truncation_error :
    ‖(1/4 + 64*cuspM 2) - (1/4 + ∑ k ∈ range 5, cuspFastSummand k)‖ <
       (1/10^11 : ℝ) := by
  let B (k : ℕ) := (64*11/(10*π))*(11+2*(k:ℝ))^2*Real.exp (-π*(11+2*(k:ℝ)))
  have hsum : Summable B := by
    have hinj : Function.Injective (fun k : ℕ => 11+2*k) := by
      intro x y h
      change 11+2*x = 11+2*y at h
      omega
    have hs := ((Real.summable_pow_mul_exp_neg_nat_mul 2 Real.pi_pos).comp_injective hinj).mul_left
      (64*11/(10*π))
    simpa [B, Function.comp_def, Nat.cast_add, Nat.cast_mul, ← mul_assoc] using hs
  have hnorm : Summable (fun k : ℕ => ‖cuspFastSummand (k+5)‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) cuspFastSummand_tail_bound
  have hB : (∑' k, B k) < (1/10^11:ℝ) := by
    dsimp only [B]
    simp_rw [mul_assoc]
    rw [tsum_mul_left]
    exact cuspFastGeometricTail.trans_lt cuspFastGeometricCertificate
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
  rw [heq]
  exact (norm_tsum_le_tsum_norm hnorm).trans_lt
    ((hnorm.tsum_le_tsum cuspFastSummand_tail_bound hsum).trans_lt hB)

end
end PersymmetricExtremals.Chains.SineContinuum
