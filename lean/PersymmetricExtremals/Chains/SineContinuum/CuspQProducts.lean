import Mathlib.Analysis.SpecialFunctions.Log.Summable
import PersymmetricExtremals.Chains.SineContinuum.CuspFormEta

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex
open scoped Real

noncomputable section

/-- Euler's product over the positive exponents. -/
def cuspQMinus (q : ℂ) : ℂ := ∏' n : ℕ, (1-q^(n+1))

/-- The plus-sign product over the positive exponents. -/
def cuspQPlus (q : ℂ) : ℂ := ∏' n : ℕ, (1+q^(n+1))

/-- The minus-sign product over the positive odd exponents. -/
def cuspQOddMinus (q : ℂ) : ℂ := ∏' n : ℕ, (1-q^(2*n+1))

/-- The plus-sign product over the positive odd exponents. -/
def cuspQOddPlus (q : ℂ) : ℂ := ∏' n : ℕ, (1+q^(2*n+1))

private theorem cuspQPowers_summable {q : ℂ} (hq : ‖q‖ < 1)
    {a : ℕ} (ha : a ≠ 0) (b : ℕ) : Summable (fun n : ℕ => ‖q^(a*n+b)‖) := by
  simp_rw [norm_pow,pow_add,pow_mul]
  exact (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) _)
    (pow_lt_one₀ (norm_nonneg q) hq ha)).mul_right _

theorem cuspQMinus_multipliable {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ => 1-q^(n+1)) := by
  simpa only [one_mul] using
    (multipliable_one_sub_of_summable (cuspQPowers_summable hq (a:=1) one_ne_zero 1))

theorem cuspQPlus_multipliable {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ => 1+q^(n+1)) := by
  simpa only [one_mul] using
    (multipliable_one_add_of_summable (cuspQPowers_summable hq (a:=1) one_ne_zero 1))

private theorem cuspQOddMinus_multipliable {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ => 1-q^(2*n+1)) :=
  multipliable_one_sub_of_summable (cuspQPowers_summable hq (a:=2) (by decide) 1)

private theorem cuspQOddPlus_multipliable {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ => 1+q^(2*n+1)) :=
  multipliable_one_add_of_summable (cuspQPowers_summable hq (a:=2) (by decide) 1)

private theorem cuspQSquare_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q^2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq (by decide)

theorem cuspQMinus_nonzero {q : ℂ} (hq : ‖q‖ < 1) : cuspQMinus q ≠ 0 := by
  unfold cuspQMinus
  simp only [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n h
    have hh : q^(n+1)=1 := by linear_combination -h
    have hlt : ‖q^(n+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    rw [hh,norm_one] at hlt
    exact (lt_irrefl 1 hlt)
  · simpa only [norm_neg,one_mul] using cuspQPowers_summable hq (a:=1) one_ne_zero 1

theorem cuspQMinus_sq {q : ℂ} (hq : ‖q‖ < 1) :
    cuspQMinus (q^2) = cuspQMinus q*cuspQPlus q := by
  rw [cuspQMinus, cuspQMinus, cuspQPlus,
    ← (cuspQMinus_multipliable hq).tprod_mul (cuspQPlus_multipliable hq)]
  apply tprod_congr
  intro n
  rw [← pow_mul, show 2*(n+1)=(n+1)*2 by omega, pow_mul]
  ring

theorem cuspQMinus_even_odd {q : ℂ} (hq : ‖q‖ < 1) :
    cuspQMinus (q^2)*cuspQOddMinus q = cuspQMinus q := by
  let f (n : ℕ) := 1-q^(n+1)
  have hE : (fun n : ℕ => f (2*n)) = fun n => 1-q^(2*n+1) := rfl
  have hO : (fun n : ℕ => f (2*n+1)) = fun n => 1-(q^2)^(n+1) := by
    funext n
    dsimp only [f]
    rw [← pow_mul,show 2*n+1+1=2*(n+1) by omega]
  have h := tprod_even_mul_odd (f:=f) (by rw [hE]; exact cuspQOddMinus_multipliable hq)
    (by rw [hO]; exact cuspQMinus_multipliable (cuspQSquare_norm_lt_one hq))
  simp only [hE,hO] at h
  rw [mul_comm]
  exact h

theorem cuspEuler_odd_even {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1+q^(n+1))*(1-q^(2*n+1))) = 1 := by
  rw [(cuspQPlus_multipliable hq).tprod_mul (cuspQOddMinus_multipliable hq)]
  change cuspQPlus q*cuspQOddMinus q = 1
  have hn := cuspQMinus_nonzero (cuspQSquare_norm_lt_one hq)
  apply (mul_left_cancel₀ hn)
  have hh := cuspQMinus_sq hq
  conv_lhs => rw [← mul_assoc, mul_comm (cuspQMinus (q^2)), mul_assoc, cuspQMinus_even_odd hq]
  rw [mul_comm,← hh,mul_one]

theorem cuspQPlus_neg {q : ℂ} (hq : ‖q‖ < 1) :
    cuspQPlus (-q) = cuspQPlus (q^2)*cuspQOddMinus q := by
  let f (n : ℕ) := 1+(-q)^(n+1)
  have hE : (fun n : ℕ => f (2*n)) = fun n => 1-q^(2*n+1) := by
    funext n
    dsimp only [f]
    rw [pow_succ,show (-q)^(2*n)=q^(2*n) by simp only [pow_mul,neg_sq],pow_succ]
    ring
  have hO : (fun n : ℕ => f (2*n+1)) = fun n => 1+(q^2)^(n+1) := by
    funext n
    dsimp only [f]
    rw [show 2*n+1+1=2*(n+1) by omega,pow_mul,neg_sq]
  have h := tprod_even_mul_odd (f:=f) (by rw [hE]; exact cuspQOddMinus_multipliable hq)
    (by rw [hO]; exact cuspQPlus_multipliable (cuspQSquare_norm_lt_one hq))
  simp only [hE,hO] at h
  rw [mul_comm]
  exact h.symm

theorem cuspQOddMinus_sq {q : ℂ} (hq : ‖q‖ < 1) :
    cuspQOddMinus (q^2) = cuspQOddMinus q*cuspQOddPlus q := by
  rw [cuspQOddMinus,cuspQOddMinus,cuspQOddPlus,
    ← (cuspQOddMinus_multipliable hq).tprod_mul (cuspQOddPlus_multipliable hq)]
  apply tprod_congr
  intro n
  rw [← pow_mul,show 2*(2*n+1)=(2*n+1)*2 by omega,pow_mul]
  ring

theorem cuspEta_eq_QMinus (z : ℂ) :
    ModularForm.eta z =
      Complex.exp (π*I*z/12)*cuspQMinus (cuspNome z) := by
  rw [ModularForm.eta,Function.Periodic.qParam,cuspQMinus]
  simp only [ModularForm.eta_q_eq_pow,cuspNome,ofReal_ofNat]
  congr 2
  ring

theorem cuspNome_double (z : ℂ) : cuspNome (2*z) = cuspNome z^2 := by
  rw [cuspNome,cuspNome,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
