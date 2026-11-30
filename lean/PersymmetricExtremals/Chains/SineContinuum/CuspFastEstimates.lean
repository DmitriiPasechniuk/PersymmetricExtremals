import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Sqrt

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Finset
open scoped Real

noncomputable section

/-- The four reciprocal powers in Theorem 1.4. -/
def cuspFastBracket (n : ℕ) : ℝ :=
  1 / (2 * π * n) + 1 / (π^2 * n^2) + 3 / (2 * π^3 * n^3) + 3 / (2 * π^4 * n^4)

theorem cuspFastBracket_le {n : ℕ} (hn : 11 ≤ n) :
    cuspFastBracket n ≤ 11 / (20 * π * n) := by
  let x := π * (n : ℝ)
  have hn' : 11 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : 33 ≤ x := by dsimp [x]; nlinarith [Real.pi_gt_d2]
  have hx0 : 0 < x := by linarith
  have h₁ : 1 / x ≤ 1 / 33 := one_div_le_one_div_of_le (by norm_num) hx
  have h₂ : 3 / (2*x^2) ≤ 3 / (2*33^2) := by gcongr
  have h₃ : 3 / (2*x^3) ≤ 3 / (2*33^3) := by gcongr
  have hsum : 1/2 + 1/x + 3/(2*x^2) + 3/(2*x^3) ≤ 11/20 := by
    linarith only [h₁, h₂, h₃]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  convert (div_le_div_of_nonneg_right hsum hx0.le) using 1 <;>
    simp only [cuspFastBracket, x] <;> field_simp

theorem divisorCount_le_twice_sqrt (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  let m := n.sqrt
  have hd (d : ℕ) (h : d ∈ n.divisors) : 0 < d ∧ 0 < n / d ∧ n = d * (n / d) := by
    have hdiv := (Nat.mem_divisors.mp h).1
    have hdp := Nat.pos_of_dvd_of_pos hdiv hn
    have he := (Nat.mul_div_cancel' hdiv).symm
    have hq : 0 < n / d := by
      by_contra! hzero
      rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at he
      omega
    exact ⟨hdp, hq, he⟩
  let F (d : ℕ) := if d ≤ m then d else m + n / d
  have hmap : Set.MapsTo F (↑n.divisors : Set ℕ) (↑(Finset.Icc 1 (2*m)) : Set ℕ) := by
    intro d hm
    have ⟨hp,hq,he⟩ := hd d hm
    change F d ∈ Finset.Icc 1 (2*m)
    rw [Finset.mem_Icc]
    dsimp [F]
    split_ifs with h
    · omega
    · have hc : n / d ≤ m := (Nat.le_sqrt_of_eq_mul he).resolve_left h
      omega
  have hinj : Set.InjOn F (↑n.divisors : Set ℕ) := by
    intro a ha b hb hab
    have ⟨_, hqa, hea⟩ := hd a ha
    have ⟨_, hqb, heb⟩ := hd b hb
    dsimp [F] at hab
    split_ifs at hab with ha' hb' hb'
    · exact hab
    · omega
    · omega
    · have h : n / a = n / b := by omega
      rw [← h] at heb
      exact Nat.eq_of_mul_eq_mul_right hqa (hea.symm.trans heb)
  have hcard := Finset.card_le_card_of_injOn F hmap hinj
  rw [Nat.card_Icc] at hcard
  have hcard' : (n.divisors.card : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show n.divisors.card ≤ 2*m by omega)
  have hm : (m : ℝ) ≤ Real.sqrt (n : ℝ) := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (by exact_mod_cast Nat.sqrt_le' n)
  exact hcard'.trans (mul_le_mul_of_nonneg_left hm (by norm_num))

theorem cuspExp_neg_pi_lt_one_div_twentyThree : Real.exp (-π) < 1/23 := by
  have h : 23 < Real.exp (157/50 : ℝ) := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 157/50) 15)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have h' := h.trans (Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_d2] : (157/50 : ℝ) < π))
  rw [Real.exp_neg, one_div]
  exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).2 h'

/-- The numerical comparison in the geometric tail estimate of §8e. -/
theorem cuspFastGeometricCertificate :
    23 * 11^2 * Real.exp (-11*π) /
      (1 - (13/11 : ℝ)^2 * Real.exp (-2*π)) < (1 / 10^11 : ℝ) := by
  let q := Real.exp (-π)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q ≤ 1/23 := cuspExp_neg_pi_lt_one_div_twentyThree.le
  have htwo : Real.exp (-2*π) = q^2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have heleven : Real.exp (-11*π) = q^11 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [htwo, heleven]
  have hden : 0 < 1 - (13/11 : ℝ)^2 * q^2 := by
    have h := pow_le_pow_left₀ hq.le hq₁ 2
    nlinarith
  have hp := pow_le_pow_left₀ hq.le hq₁ 11
  have hp₂ := pow_le_pow_left₀ hq.le hq₁ 2
  apply (div_lt_iff₀ hden).2
  nlinarith only [hp, hp₂]

theorem cuspFastGeometricTail :
    (64*11/(10*π)) * (∑' k : ℕ, (11 + 2*(k : ℝ))^2 *
      Real.exp (-π*(11 + 2*(k : ℝ)))) ≤
      23 * 11^2 * Real.exp (-11*π) /
        (1 - (13/11 : ℝ)^2 * Real.exp (-2*π)) := by
  let n (k : ℕ) : ℝ := 11 + 2 * k
  let F (k : ℕ) : ℝ := (n k)^2 * Real.exp (-π*n k)
  let r : ℝ := (13/11)^2 * Real.exp (-2*π)
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hExp : Real.exp (-2*π) = Real.exp (-π)^2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hr₁ : r < 1 := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le
      cuspExp_neg_pi_lt_one_div_twentyThree.le 2
    dsimp [r]
    rw [hExp]
    nlinarith
  have hn (k : ℕ) : 11 ≤ n k := by dsimp only [n]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hstep (k : ℕ) : F (k+1) ≤ F k*r := by
    have hn' : n (k+1) = n k+2 := by push_cast [n]; ring
    have hsq : (n k+2)^2 ≤ ((13/11)*n k)^2 :=
      pow_le_pow_left₀ (by linarith [hn k]) (by linarith [hn k]) 2
    have h_exp : Real.exp (-π*(n k+2)) = Real.exp (-π*n k)*Real.exp (-2*π) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp [F,r]
    rw [hn', h_exp]
    calc
      _ ≤ ((13/11)*n k)^2 * (Real.exp (-π*n k)*Real.exp (-2*π)) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = _ := by ring
  have hmaj (k : ℕ) : F k ≤ F 0*r^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      exact (hstep k).trans (mul_le_mul_of_nonneg_right ih hr₀)
  have hg := (summable_geometric_of_lt_one hr₀ hr₁).mul_left (F 0)
  have hF : Summable F := hg.of_nonneg_of_le (fun k => by unfold F; positivity) hmaj
  have hsum := hF.tsum_le_tsum hmaj hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁] at hsum
  have hconst : 64*11/(10*π) ≤ (23 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 10*π)).2
    linarith [Real.pi_gt_d2]
  have hsum₀ : 0 ≤ ∑' k, F k := tsum_nonneg fun k => by unfold F; positivity
  change (64*11/(10*π)) * (∑' k, F k) ≤ _
  calc
    _ ≤ 23 * ∑' k, F k := mul_le_mul_of_nonneg_right hconst hsum₀
    _ ≤ 23 * (F 0*(1-r)⁻¹) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by
      simp only [F,n,r,Nat.cast_zero,mul_zero, add_zero,div_eq_mul_inv]
      rw [show -π * 11 = -11 * π by ring]
      ring


end
end PersymmetricExtremals.Chains.SineContinuum
