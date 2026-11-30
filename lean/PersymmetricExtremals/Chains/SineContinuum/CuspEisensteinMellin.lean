import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LSeries.Dirichlet
import PersymmetricExtremals.Chains.SineContinuum.CuspDirichletValues

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter Finset
open scoped Real LSeries.notation

noncomputable section

/-- The coefficients of the twisted Eisenstein contribution in (8.5). -/
def cuspEisensteinCoefficient (n : ℕ) : ℂ :=
  cuspCharacter n * (ArithmeticFunction.sigma 5 n : ℂ)

/-- The function (S) in (8.5). -/
def cuspEisensteinAxis (r : ℝ) : ℂ :=
  ∑' n : ℕ, cuspEisensteinCoefficient n * (Real.exp (-(π*(n : ℝ)/2)*r) : ℂ)

private theorem norm_cuspEisensteinCoefficient (n : ℕ) :
    ‖cuspEisensteinCoefficient n‖ ≤ (n : ℝ)^6 := by
  unfold cuspEisensteinCoefficient
  rw [norm_mul, cuspCharacter_sin, norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have h := ArithmeticFunction.sigma_le_pow_succ 5 n
  have h' : (ArithmeticFunction.sigma 5 n : ℝ) ≤ (n : ℝ)^6 := by exact_mod_cast h
  calc
    _ ≤ 1 * (ArithmeticFunction.sigma 5 n : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ ≤ _ := by simpa only [one_mul] using h'

theorem cuspEisensteinAxis_hasSum {r : ℝ} (hr : 0 < r) :
    HasSum (fun n : ℕ => cuspEisensteinCoefficient n * (Real.exp (-(π*(n : ℝ)/2)*r) : ℂ))
      (cuspEisensteinAxis r) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul 6 (show 0 < π*r/2 by positivity)
  apply Summable.hasSum
  apply h.of_norm_bounded
  intro n
  rw [norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp]
  rw [show -(π*(n : ℝ)/2)*r = -(π*r/2)*n by ring]
  exact mul_le_mul_of_nonneg_right (norm_cuspEisensteinCoefficient n) (by positivity)

private theorem cuspEisenstein_absMellin_summable {s : ℂ} (hs : 7 < s.re) :
    Summable (fun n : ℕ => ‖cuspEisensteinCoefficient n‖/(π*(n : ℝ)/2)^s.re) := by
  have hs' : (6 : ℝ) - s.re < -1 := by linarith
  have h := (Real.summable_nat_rpow.mpr hs').mul_left ((π/2)^(-s.re))
  refine h.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [cuspEisensteinCoefficient]
    positivity
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (n : ℝ)^6 / (π*n/2)^s.re :=
      div_le_div_of_nonneg_right (norm_cuspEisensteinCoefficient n) (by positivity)
    _ = (π/2)^(-s.re) * (n : ℝ)^((6 : ℝ) - s.re) := by
      rw [show π*(n:ℝ)/2 = (π/2)*n by ring, Real.mul_rpow (by positivity) hn₀.le,
        Real.rpow_neg (by positivity), Real.rpow_sub hn₀,
        show (n : ℝ)^(6:ℝ) = (n : ℝ)^(6:ℕ) by norm_num]
      ring

private theorem cuspEisensteinCoefficient_convolution :
    cuspEisensteinCoefficient =
      cuspCharacter ⍟ (fun n : ℕ => cuspCharacter n * (n : ℂ)^5) := by
  have h : (fun n : ℕ => ((ArithmeticFunction.sigma 5 n : ℕ) : ℂ)) =
      (fun _ : ℕ => (1 : ℂ)) ⍟ (fun n : ℕ => (n : ℂ)^5) := by
    ext n
    rw [LSeries.convolution_def]
    change _ = ∑ p ∈ n.divisorsAntidiagonal, (1 : ℂ) * (p.2:ℂ)^5
    rw [Nat.sum_divisorsAntidiagonal (fun _ y : ℕ => (1 : ℂ) * (y:ℂ)^5),
      ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum]
    simp
  have ht := cuspDirichletCharacter.mul_convolution_distrib
    (fun _ : ℕ => (1 : ℂ)) (fun n : ℕ => (n : ℂ)^5)
  rw [← h] at ht
  have hχ : (fun n : ℕ => cuspDirichletCharacter (n : ZMod 4)) = cuspCharacter := rfl
  rw [hχ] at ht
  have h₁ : cuspCharacter * (fun _ : ℕ => (1 : ℂ)) = cuspCharacter := by
    ext n
    simp only [Pi.mul_apply, mul_one]
  rw [h₁] at ht
  exact ht.symm

private theorem cuspCharacter_weighted_term (s : ℂ) (n : ℕ) :
    LSeries.term (fun m : ℕ => cuspCharacter m * (m : ℂ)^5) s n =
      LSeries.term cuspCharacter (s-5) n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne',
    Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn.ne'), cpow_ofNat]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

private theorem cuspEisensteinCoefficient_LSeries {s : ℂ} (hs : 7 < s.re) :
    LSeries cuspEisensteinCoefficient s =
      cuspDirichletCharacter.LFunction s * cuspDirichletCharacter.LFunction (s-5) := by
  have hs₅ : 1 < (s-5).re := by rw [sub_re, show (5:ℂ).re = 5 by norm_num]; linarith
  have hs₁ : 1 < s.re := by linarith
  have hsum : LSeriesSummable cuspCharacter s := ZMod.LSeriesSummable_of_one_lt_re
    (fun j => cuspDirichletCharacter j) hs₁
  have hsum₅ : LSeriesSummable (fun n => cuspCharacter n * (n:ℂ)^5) s := by
    have h₅ : LSeriesSummable cuspCharacter (s-5) :=
      ZMod.LSeriesSummable_of_one_lt_re (fun j => cuspDirichletCharacter j) hs₅
    unfold LSeriesSummable at h₅ ⊢
    rw [funext (cuspCharacter_weighted_term s)]
    exact h₅
  rw [cuspEisensteinCoefficient_convolution, LSeries_convolution' hsum hsum₅,
    DirichletCharacter.LFunction_eq_LSeries _ hs₁,
    DirichletCharacter.LFunction_eq_LSeries _ hs₅]
  congr 1
  simp only [LSeries, cuspCharacter_weighted_term, cuspDirichletCharacter_nat]

theorem cuspEisensteinAxis_mellin_of_re_gt {s : ℂ} (hs : 7 < s.re) :
    mellin cuspEisensteinAxis s = Gamma s * (2/(π : ℂ))^s *
      cuspDirichletCharacter.LFunction s * cuspDirichletCharacter.LFunction (s-5) := by
  have hpos (n : ℕ) : cuspEisensteinCoefficient n = 0 ∨ 0 < π*(n : ℝ)/2 := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact Or.inl (by simp [cuspEisensteinCoefficient])
    · exact Or.inr (by positivity)
  have h := hasSum_mellin hpos (by linarith : 0 < s.re)
    (fun t ht => cuspEisensteinAxis_hasSum ht) (cuspEisenstein_absMellin_summable hs)
  rw [← h.tsum_eq, mul_assoc (Gamma s * _), ← cuspEisensteinCoefficient_LSeries hs, LSeries, ← tsum_mul_left]
  congr 1 with n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [cuspEisensteinCoefficient]
  have hπ : 0 < π/2 := by positivity
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn.ne', show π*(n:ℝ)/2 = (π/2)*n by ring,
    ofReal_mul, Complex.mul_cpow_ofReal_nonneg hπ.le hn₀.le]
  have hbase : ((π/2:ℝ):ℂ)≠0 := ofReal_ne_zero.mpr hπ.ne'
  have hsp : (((π/2:ℝ):ℂ)^s)≠0 := cpow_ne_zero_iff.mpr (Or.inl hbase)
  rw [show 2/(π:ℂ) = ((π/2:ℝ):ℂ)⁻¹ by push_cast; field_simp,
    Complex.inv_cpow _ _ (arg_ofReal_of_nonneg hπ.le ▸ Real.pi_pos.ne)]
  push_cast
  field_simp

end
end PersymmetricExtremals.Chains.SineContinuum
