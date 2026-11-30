import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Rational enclosures for the four-integral certificate. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set MeasureTheory Finset

/-- The finite arctangent expansion used in Machin's formula. -/
def periodArctanPartial (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range N, (-1:ℝ)^k*x^(2*k+1)/((2*k+1:ℕ):ℝ)

private theorem arctan_remainder (x : ℝ) (N : ℕ) :
    arctan x = periodArctanPartial N x +
      (-1:ℝ)^N * ∫ t in (0:ℝ)..x, t^(2*N)/(1+t^2) := by
  have hf (t : ℝ) : 0 < 1+t^2 := by positivity
  have hI (j : ℕ) : IntervalIntegrable (fun t : ℝ => t^j/(1+t^2)) volume 0 x :=
    ((continuous_id.pow j).div (by fun_prop) (fun t => (hf t).ne')).intervalIntegrable _ _
  induction N with
  | zero =>
    simp [periodArctanPartial]
  | succ N ih =>
    have hs : periodArctanPartial (N+1) x =
        periodArctanPartial N x+(-1:ℝ)^N*x^(2*N+1)/((2*N+1:ℕ):ℝ) :=
      sum_range_succ _ _
    rw [ih, hs, pow_succ (-1:ℝ)]
    have hInt : (∫ t in (0:ℝ)..x, t^(2*N)/(1+t^2)) =
        (∫ t in (0:ℝ)..x, t^(2*N)) - ∫ t in (0:ℝ)..x, t^(2*(N+1))/(1+t^2) := by
      rw [← intervalIntegral.integral_sub
        (by apply Continuous.intervalIntegrable; fun_prop) (hI _)]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [show 2*(N+1)=2*N+2 by omega, pow_add]
      field_simp
      ring
    rw [hInt, integral_pow]
    simp only [zero_pow (by omega : 2*N+1 ≠ 0), sub_zero]
    push_cast
    ring

theorem period_arctan_even_lower {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : Even N) :
    periodArctanPartial N x ≤ arctan x := by
  rw [arctan_remainder x N, hN.neg_one_pow, one_mul]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hx
    (fun t ht => div_nonneg (pow_nonneg ht.1 _) (by positivity)))

theorem period_arctan_odd_upper {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : Odd N) :
    arctan x ≤ periodArctanPartial N x := by
  rw [arctan_remainder x N, hN.neg_one_pow, neg_one_mul, ← sub_eq_add_neg]
  exact sub_le_self _ (intervalIntegral.integral_nonneg hx
    (fun t ht => div_nonneg (pow_nonneg ht.1 _) (by positivity)))

theorem period_machin_formula :
    π = 16*arctan (1/5) - 4*arctan (1/239) := by
  rw [one_div, one_div]
  linarith [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]

theorem period_machin_enclosure :
    let lo := 16*periodArctanPartial 6 (1/5) - 4*periodArctanPartial 1 (1/239)
    let hi := 16*periodArctanPartial 5 (1/5) - 4*periodArctanPartial 2 (1/239)
    314/100 < lo ∧ lo ≤ π ∧ π ≤ hi ∧ hi < 315/100 := by
  have h₁ := period_arctan_even_lower (show (0:ℝ) ≤ 1/5 by norm_num)
    (N := 6) (by decide)
  have h₂ := period_arctan_odd_upper (show (0:ℝ) ≤ 1/5 by norm_num)
    (N := 5) (by decide)
  have h₃ := period_arctan_even_lower (show (0:ℝ) ≤ 1/239 by norm_num)
    (N := 2) (by decide)
  have h₄ := period_arctan_odd_upper (show (0:ℝ) ≤ 1/239 by norm_num)
    (N := 1) (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [periodArctanPartial, sum_range_succ]
  · rw [period_machin_formula]
    linarith
  · rw [period_machin_formula]
    linarith
  · norm_num [periodArctanPartial, sum_range_succ]

/-- The terms of the expansion of `2 * artanh (1/3)`. -/
def periodLogTerm (k : ℕ) : ℝ := 2*(1/((2*k+1:ℕ):ℝ))*(1/3)^(2*k+1)

theorem period_log_artanh : log 2 = 2*artanh (1/3) := by
  rw [artanh_eq_half_log (by norm_num : (1/3:ℝ) ∈ Set.Icc (-1:ℝ) 1)]
  norm_num
  ring

theorem periodLogTerm_hasSum : HasSum periodLogTerm (log 2) := by
  convert hasSum_log_one_add_inv (a := (1:ℝ)) (by norm_num) using 1
  · funext k
    norm_num [periodLogTerm]
  · norm_num

theorem period_log_enclosure :
    let lo := ∑ k ∈ range 8, periodLogTerm k
    let hi := lo+(9/8)*periodLogTerm 8
    6931471/10^7 < lo ∧ lo ≤ log 2 ∧ log 2 ≤ hi ∧ hi < 6931472/10^7 := by
  have hrewrite : (∑ k ∈ range 8, periodLogTerm k) + (∑' j, periodLogTerm (j+8)) = log 2 :=
    (periodLogTerm_hasSum.summable.sum_add_tsum_nat_add 8).trans periodLogTerm_hasSum.tsum_eq
  have hnonneg : 0 ≤ ∑' j, periodLogTerm (j+8) :=
    tsum_nonneg (fun _ => by unfold periodLogTerm; positivity)
  have hgeom : Summable (fun j : ℕ => periodLogTerm 8 * (1/9:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/9:ℝ)) (by norm_num)).mul_left _
  have hu (j : ℕ) : periodLogTerm (j+8) ≤ periodLogTerm 8*(1/9:ℝ)^j := by
    unfold periodLogTerm
    have hpow : (1/3:ℝ)^(2*(j+8)+1) = (1/3:ℝ)^17*(1/9:ℝ)^j := by
      rw [show 2*(j+8)+1=17+2*j by omega, pow_add, pow_mul]
      norm_num
    have hd : 1 / ((2*(j+8)+1:ℕ):ℝ) ≤ 1/17 := by
      apply one_div_le_one_div_of_le (by norm_num)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [hpow]
    calc
      _ ≤ 2*(1/17:ℝ)*((1/3:ℝ)^17*(1/9:ℝ)^j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity)
      _ = _ := by
        norm_num
        ring
  have htail := ((summable_nat_add_iff 8).2 periodLogTerm_hasSum.summable).tsum_le_tsum hu hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/9:ℝ)) (by norm_num)] at htail
  norm_num at htail
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [periodLogTerm, sum_range_succ]
  · linarith
  · linarith
  · norm_num [periodLogTerm, sum_range_succ]

theorem period_sqrt_two_enclosure :
    141421/10^5 < sqrt 2 ∧ sqrt 2 < 141422/10^5 :=
  ⟨(lt_sqrt (by norm_num)).2 (by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num)⟩

end

end PersymmetricExtremals.Chains.SineContinuum
