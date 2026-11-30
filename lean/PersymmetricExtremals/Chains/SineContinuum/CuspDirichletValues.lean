import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import PersymmetricExtremals.Chains.SineContinuum.CuspDirichlet

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set
open scoped Real

noncomputable section

/-- The quadratic character of conductor four, with complex values. -/
def cuspDirichletCharacter : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

@[simp]
theorem cuspDirichletCharacter_nat (n : ℕ) :
    cuspDirichletCharacter (n : ZMod 4) = cuspCharacter n := rfl

theorem cuspCharacter_sin (n : ℕ) :
    cuspCharacter n = (Real.sin (π * n / 2) : ℂ) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    have hχ : ZMod.χ₄ (n : ZMod 4) = 0 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      simp only [show n % 2 = 0 by omega, ite_true]
    rw [cuspCharacter, hχ]
    norm_cast
    rw [hn, Nat.cast_mul, Nat.cast_ofNat, show π * (2 * (k : ℝ)) / 2 = k * π by ring,
      Real.sin_nat_mul_pi]
  · have hn : n = 2 * k + 1 := by omega
    rw [hn, cuspCharacter_odd, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    rw [show π * (2 * (k : ℝ) + 1) / 2 = π / 2 + k * π by ring,
      Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
    simp

theorem cuspCharacter_I_pow_odd {n : ℕ} (hn : Odd n) :
    I ^ n = I * cuspCharacter n := by
  obtain ⟨k, rfl⟩ := hn
  rw [cuspCharacter_odd,
    pow_succ, pow_mul, I_sq, mul_comm]

theorem cuspDirichletCharacter_L_three :
    cuspDirichletCharacter.LFunction 3 = (π : ℂ) ^ 3 / 32 := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ (by norm_num : 1 < (3 : ℂ).re)]
  have h := Complex.hasSum_ofReal.mpr hasSum_L_function_mod_four_eval_three
  have hterm : HasSum (LSeries.term (fun n => cuspDirichletCharacter (n : ZMod 4)) 3)
      ((π^3 / 32 : ℝ) : ℂ) := by
    refine h.congr_fun (fun n => ?_)
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn.ne', cuspDirichletCharacter_nat, cuspCharacter_sin,
      ofReal_mul, ofReal_div, ofReal_pow, ofReal_one, ofReal_natCast, cpow_ofNat]
    ring
  simpa only [LSeries, ofReal_div, ofReal_pow, ofReal_ofNat] using hterm.tsum_eq

private theorem bernoulliThreeMap (x : ℚ) :
    (Polynomial.aeval (algebraMap ℚ ℂ x)) (Polynomial.bernoulli 3) =
      algebraMap ℚ ℂ (x^3 - 3/2 * x^2 + x/2) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_apply]
  congr 1
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_add,
    Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add, _root_.bernoulli_one]
  rw [bernoulli_eq_bernoulli'_of_ne_one zero_ne_one, bernoulli'_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1), bernoulli'_three]
  norm_num [Nat.choose]
  ring

theorem cuspDirichletCharacter_L_neg_two :
    cuspDirichletCharacter.LFunction (-2) = -(1 : ℂ) / 2 := by
  unfold DirichletCharacter.LFunction ZMod.LFunction
  have hsum : (∑ j : ZMod 4, cuspDirichletCharacter j * HurwitzZeta.hurwitzZeta
      (ZMod.toAddCircle j) (-2)) =
      HurwitzZeta.hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) (-2) -
      HurwitzZeta.hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) (-2) := by
    let f (j : ZMod 4) := cuspDirichletCharacter j *
      HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) (-2)
    change (∑ j : Fin 4, f j) = _
    rw [Fin.sum_univ_four]
    have hcast (n : ℕ) (hn : n < 4) :
        ZMod.toAddCircle (n : ZMod 4) = ((n / 4 : ℝ) : UnitAddCircle) := by
      rw [ZMod.toAddCircle_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hn]
      norm_num
    have h0 : cuspDirichletCharacter (0 : ZMod 4) = 0  := by norm_num [cuspDirichletCharacter, MulChar.ringHomComp_apply, ZMod.χ₄_apply]
    have h1 : cuspDirichletCharacter (1 : ZMod 4) = 1  := by norm_num [cuspDirichletCharacter, MulChar.ringHomComp_apply, ZMod.χ₄_apply]
    have h2 : cuspDirichletCharacter (2 : ZMod 4) = 0  := by norm_num [cuspDirichletCharacter, MulChar.ringHomComp_apply, ZMod.χ₄_apply]
    have h3 : cuspDirichletCharacter (3 : ZMod 4) = -1  := by norm_num [cuspDirichletCharacter, MulChar.ringHomComp_apply, ZMod.χ₄_apply]
    have hc1 : ZMod.toAddCircle (1 : ZMod 4) = ((1/4 : ℝ) : UnitAddCircle) :=
      by simpa only [Nat.cast_one] using hcast 1 (by decide)
    have hc3 : ZMod.toAddCircle (3 : ZMod 4) = ((3/4 : ℝ) : UnitAddCircle) :=
      by simpa only [Nat.cast_ofNat] using hcast 3 (by decide)
    change f 0 + f 1 + f 2 + f 3 = _
    unfold f
    rw [h0, h1, h2, h3, hc1, hc3]
    ring
  rw [hsum]
  have h₁ := HurwitzZeta.hurwitzZeta_neg_nat (k := 2) (by decide : (2 : ℕ) ≠ 0)
      (show (1 / 4 : ℝ) ∈ Icc 0 1 by norm_num)
  have h₃ := HurwitzZeta.hurwitzZeta_neg_nat (k := 2) (by decide : (2 : ℕ) ≠ 0)
      (show (3 / 4 : ℝ) ∈ Icc 0 1 by norm_num)
  norm_num at h₁ h₃ ⊢
  rw [h₁, h₃]
  rw [show (1/4 : ℂ) = algebraMap ℚ ℂ (1/4 : ℚ) by norm_num,
      show (3/4 : ℂ) = algebraMap ℚ ℂ (3/4 : ℚ) by norm_num,
      bernoulliThreeMap, bernoulliThreeMap]
  norm_num

theorem cuspDirichletCharacter_primitive : cuspDirichletCharacter.IsPrimitive := by
  let χ := cuspDirichletCharacter
  have hd := χ.conductor_dvd_level
  have hb : χ.conductor ≤ 4 := Nat.le_of_dvd (by decide) hd
  by_contra! h
  change χ.conductor ≠ 4 at h
  have hd₂ : χ.conductor ∣ 2 :=
    (show ∀ n ∈ Finset.range 5, n ∣ 4 → n ≠ 4 → n ∣ 2 by decide)
      _ (Finset.mem_range.mpr (by omega)) hd h
  obtain ⟨h₂₄, ψ, hψ⟩ := DirichletCharacter.FactorsThrough.mono χ (DirichletCharacter.factorsThrough_conductor χ) hd₂ (by decide : 2 ∣ 4)
  have h₃ := congrArg (fun f : DirichletCharacter ℂ 4 => f ((3 : ℤ) : ZMod 4)) hψ
  change χ ((3 : ℤ) : ZMod 4) = (DirichletCharacter.changeLevel h₂₄ ψ) ((3 : ℤ) : ZMod 4) at h₃
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ h₂₄ (by decide : IsCoprime (3 : ℤ) 4)] at h₃
  rw [show ((3 : ℤ) : ZMod 2) = 1 by decide, map_one] at h₃
  norm_num [χ, cuspDirichletCharacter, MulChar.ringHomComp_apply, ZMod.χ₄_apply] at h₃

theorem cuspDirichletCharacter_gauss :
    gaussSum cuspDirichletCharacter ZMod.stdAddChar = 2*I := by
  unfold gaussSum
  let f (j : ZMod 4) := cuspDirichletCharacter j * ZMod.stdAddChar j
  change (∑ j : Fin 4, f j) = _
  rw [Fin.sum_univ_four]
  change f 0 + f 1 + f 2 + f 3 = _
  unfold f
  have h0 : cuspDirichletCharacter (0 : ZMod 4) = 0 := by
    norm_num [cuspDirichletCharacter, MulChar.ringHomComp_apply, ZMod.χ₄_apply]
  have h1 : cuspDirichletCharacter (1 : ZMod 4) = 1 := map_one _
  have h2 : cuspDirichletCharacter (2 : ZMod 4) = 0 := by
    norm_num [cuspDirichletCharacter, MulChar.ringHomComp_apply, ZMod.χ₄_apply]
  have h3 : cuspDirichletCharacter (3 : ZMod 4) = -1 := by
    norm_num [cuspDirichletCharacter, MulChar.ringHomComp_apply, ZMod.χ₄_apply]
  have hA1 : ZMod.stdAddChar (1 : ZMod 4) = I := by
    change ZMod.stdAddChar ((1 : ℤ) : ZMod 4) = I
    rw [ZMod.stdAddChar_coe,
      show 2*(π:ℂ)*I*(1:ℤ)/(4:ℕ) = (π:ℂ)/2*I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have hA3 : ZMod.stdAddChar (3 : ZMod 4) = -I := by
    change ZMod.stdAddChar ((3 : ℤ) : ZMod 4) = -I
    rw [ZMod.stdAddChar_coe,
      show 2*(π:ℂ)*I*(3:ℤ)/(4:ℕ) = (π:ℂ)*I+(π:ℂ)/2*I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I, neg_one_mul]
  rw [h0, h1, h2, h3, hA1, hA3]
  ring

theorem cuspDirichletCharacter_functional_equation (s : ℂ) :
    cuspDirichletCharacter.completedLFunction (1-s) =
      (4:ℂ)^(s-1/2) * cuspDirichletCharacter.rootNumber *
        (cuspDirichletCharacter⁻¹).completedLFunction s :=
  cuspDirichletCharacter_primitive.completedLFunction_one_sub s

theorem cuspDirichletCharacter_L_reflection :
    cuspDirichletCharacter.LFunction (-2) =
      -(16 / (π : ℂ)^3) * cuspDirichletCharacter.LFunction 3 := by
  rw [cuspDirichletCharacter_L_neg_two, cuspDirichletCharacter_L_three]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  norm_num


end
end PersymmetricExtremals.Chains.SineContinuum
