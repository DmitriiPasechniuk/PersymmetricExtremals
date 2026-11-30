import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Convolution
import PersymmetricExtremals.Chains.SineContinuum.CuspFormGamma0
import PersymmetricExtremals.Chains.SineContinuum.CuspHecke
import PersymmetricExtremals.Chains.SineContinuum.CuspCoefficientExact
import PersymmetricExtremals.Chains.SineContinuum.CuspDirichlet

/-!
The Ramanujan–Petersson hypothesis is copied from the repository `AxiomMath/RamanujanPetersson`,
file `Challenge/Basic.lean`, commit `dd91d581966c5c49e9b1221afe2530e326718dba` (the `Γ₀(N)` part).
-/

namespace PersymmetricExtremals.RamanujanPeterssonGeneral

open ModularForm UpperHalfPlane CongruenceSubgroup

/-- The `n`-th `q`-expansion coefficient of a cusp form on `Γ₀(N)` (AxiomMath/RamanujanPetersson,
`Challenge/Basic.lean`, commit `dd91d581966c5c49e9b1221afe2530e326718dba`). -/
noncomputable def coeff {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n

/-- The Hecke eigenform condition at `p` with eigenvalue `c` (AxiomMath/RamanujanPetersson,
`Challenge/Basic.lean`, commit `dd91d581966c5c49e9b1221afe2530e326718dba`). -/
def IsHeckeEigenformAt {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (p : ℕ) (c : ℂ) : Prop :=
  ∀ n : ℕ, coeff f (p * n) + (if p ∣ n then (p : ℂ) ^ (k - 1) * coeff f (n / p) else 0) =
    c * coeff f n

/-- The statement of `RamanujanPeterssonGeneral.ramanujan_petersson` (hypothesis names dropped),
from AxiomMath/RamanujanPetersson, `Challenge/Basic.lean`, commit
`dd91d581966c5c49e9b1221afe2530e326718dba`. -/
def Statement : Prop :=
  ∀ (N : ℕ) [NeZero N] (k : ℤ), 2 ≤ k → ∀ f : CuspForm (Gamma0 N) k, coeff f 1 = 1 →
    (∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ c : ℂ, IsHeckeEigenformAt f p c) →
    ∀ p : ℕ, p.Prime → ¬ p ∣ N → ‖coeff f p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2)

end PersymmetricExtremals.RamanujanPeterssonGeneral

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter
open scoped Topology ArithmeticFunction.zeta ArithmeticFunction.sigma LSeries.notation

noncomputable section

/-- The cusp form `cuspFormG` has first coefficient `1`. -/
theorem cuspFormG_coeff_one : RamanujanPeterssonGeneral.coeff cuspFormG 1 = 1 :=
  (cuspFormG_coeff 1).trans cuspCoefficient_one

/-- The cusp form `cuspFormG` is a Hecke eigenform at every prime not dividing `4`. -/
theorem cuspFormG_heckeEigen : ∀ p : ℕ, p.Prime → ¬ p ∣ 4 →
    ∃ c : ℂ, RamanujanPeterssonGeneral.IsHeckeEigenformAt cuspFormG p c := by
  intro p hp hp4
  have hp2 : p ≠ 2 := fun h => hp4 (h ▸ by norm_num)
  refine ⟨cuspCoefficient p, fun n => ?_⟩
  simp only [RamanujanPeterssonGeneral.coeff, cuspFormG_coeff]
  have hz : (p : ℂ) ^ ((6 : ℤ) - 1) = (p : ℂ) ^ 5 := by norm_num
  rw [hz]
  exact cuspCoefficient_hecke hp hp2 n

private theorem pentagonalSeries_map_int :
    PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.pentagonalSeries ℂ := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    simp
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h,
      PowerSeries.coeff_pentagonalSeries_eq_zero ℂ h, map_zero]

/-- The coefficients of `g` are integers. -/
theorem cuspCoefficient_int (n : ℕ) : ∃ m : ℤ, cuspCoefficient n = m := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact ⟨0, by rw [cuspCoefficient_even, Int.cast_zero]⟩
  · refine ⟨(PowerSeries.pentagonalSeries ℤ ^ 12).coeff k, ?_⟩
    rw [cuspCoefficient_odd_formal]
    change (PowerSeries.pentagonalSeries ℂ ^ 12).coeff k = _
    rw [← pentagonalSeries_map_int, ← map_pow, PowerSeries.coeff_map]
    rfl

/-- The coefficients of `g` are real. -/
theorem cuspCoefficient_im (n : ℕ) : (cuspCoefficient n).im = 0 := by
  obtain ⟨m, hm⟩ := cuspCoefficient_int n
  rw [hm, Complex.intCast_im]

private theorem cuspCoefficient_eq_re (n : ℕ) : cuspCoefficient n = ((cuspCoefficient n).re : ℂ) :=
  Complex.ext (by simp) (by simp [cuspCoefficient_im])

private theorem cuspCoefficient_two_pow {r : ℕ} (hr : r ≠ 0) : cuspCoefficient (2 ^ r) = 0 :=
  cuspCoefficient_of_two_dvd (dvd_pow_self 2 hr)

/-- The Ramanujan–Petersson bound for `g` at every prime, under the hypothesis `hRP`. -/
theorem cuspCoefficient_prime_bound (hRP : RamanujanPeterssonGeneral.Statement) {p : ℕ}
    (hp : p.Prime) : ‖cuspCoefficient p‖ ≤ 2 * (p : ℝ) ^ ((5 : ℝ) / 2) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [show cuspCoefficient 2 = 0 by simpa using cuspCoefficient_two_pow (r := 1) one_ne_zero,
      norm_zero]
    positivity
  have hp4 : ¬p ∣ 4 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (n := 2) (by norm_num; exact h)))
  have h := hRP 4 6 (by norm_num) cuspFormG cuspFormG_coeff_one cuspFormG_heckeEigen p hp hp4
  rw [RamanujanPeterssonGeneral.coeff, cuspFormG_coeff] at h
  convert h using 3
  norm_num

private theorem real_recursion_bound (x : ℕ → ℝ) {P q : ℝ} (hq : 0 ≤ q) (hP : q ^ 2 = P)
    (h0 : x 0 = 1) (hrec : ∀ r, x (r + 2) = x 1 * x (r + 1) - P * x r) (h1 : |x 1| ≤ 2 * q)
    (r : ℕ) : |x r| ≤ (r + 1) * q ^ r := by
  have hJ : ∀ r, x (r + 1) ^ 2 - x 1 * x r * x (r + 1) + P * x r ^ 2 = P ^ (r + 1) := by
    intro r
    induction r with
    | zero => rw [h0]; ring
    | succ r ih =>
      rw [hrec r, pow_succ P (r + 1), ← ih]
      ring
  have hx1 : x 1 ^ 2 ≤ 4 * P := by
    rw [← hP]
    nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
  have hstep : ∀ r, |x (r + 1) - x 1 * x r / 2| ≤ q ^ (r + 1) := by
    intro r
    refine abs_le_of_sq_le_sq ?_ (pow_nonneg hq _)
    have h := hJ r
    have hq2 : (q ^ (r + 1)) ^ 2 = P ^ (r + 1) := by rw [← pow_mul, mul_comm, pow_mul, hP]
    rw [hq2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sq_nonneg (x r))]
  induction r with
  | zero => simp [h0]
  | succ r ih =>
    have h := hstep r
    have habs : |x (r + 1)| ≤ q ^ (r + 1) + |x 1| / 2 * |x r| := by
      calc |x (r + 1)| = |(x (r + 1) - x 1 * x r / 2) + x 1 / 2 * x r| :=
            congrArg abs (by ring)
        _ ≤ |x (r + 1) - x 1 * x r / 2| + |x 1 / 2 * x r| := abs_add_le _ _
        _ ≤ q ^ (r + 1) + |x 1| / 2 * |x r| := by
            rw [abs_mul, abs_div, abs_two]; linarith
    have h2 : |x 1| / 2 * |x r| ≤ q * ((r + 1) * q ^ r) :=
      mul_le_mul (by linarith) ih (abs_nonneg _) hq
    push_cast
    calc |x (r + 1)| ≤ q ^ (r + 1) + q * ((r + 1) * q ^ r) := by linarith
      _ = (r + 1 + 1) * q ^ (r + 1) := by ring

/-- The Deligne bound `|a(p^r)| ≤ (r+1) p^{5r/2}` for `g`, under the hypothesis `hRP`. -/
theorem cuspCoefficient_prime_pow_bound (hRP : RamanujanPeterssonGeneral.Statement) {p : ℕ}
    (hp : p.Prime) (r : ℕ) :
    ‖cuspCoefficient (p ^ r)‖ ≤ (r + 1) * (p : ℝ) ^ ((5 : ℝ) / 2 * r) := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hpow : (p : ℝ) ^ ((5 : ℝ) / 2 * r) = ((p : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by
    rw [Real.rpow_mul hpos.le, Real.rpow_natCast]
  rw [hpow]
  by_cases hp2 : p = 2
  · subst hp2
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [cuspCoefficient_one]
    · rw [cuspCoefficient_two_pow hr.ne', norm_zero]
      positivity
  set q := (p : ℝ) ^ ((5 : ℝ) / 2) with hqdef
  have hq : 0 ≤ q := by positivity
  have hP : q ^ 2 = (p : ℝ) ^ 5 := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  let x : ℕ → ℝ := fun r => (cuspCoefficient (p ^ r)).re
  have hx (r : ℕ) : cuspCoefficient (p ^ r) = (x r : ℂ) := cuspCoefficient_eq_re _
  have h0 : x 0 = 1 := by simp [x, cuspCoefficient_one]
  have hx1 : cuspCoefficient p = (x 1 : ℂ) := by rw [← hx 1, pow_one]
  have hrec (r : ℕ) : x (r + 2) = x 1 * x (r + 1) - (p : ℝ) ^ 5 * x r := by
    have h := cuspCoefficient_prime_pow_succ_succ hp hp2 r
    rw [hx, hx, hx, hx1] at h
    exact_mod_cast h
  have h1 : |x 1| ≤ 2 * q := by
    have h := cuspCoefficient_prime_bound hRP hp
    rw [hx1, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hb := real_recursion_bound x hq hP h0 hrec h1 r
  rwa [hx, Complex.norm_real, Real.norm_eq_abs]

private theorem card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

/-- The divisor bound `|a(n)| ≤ d(n) n^{5/2}` for `g`, under the hypothesis `hRP`. -/
theorem cuspCoefficient_divisor_bound (hRP : RamanujanPeterssonGeneral.Statement) (n : ℕ) :
    ‖cuspCoefficient n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 2) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ =>
    have h := cuspCoefficient_prime_pow_bound hRP hp k
    rw [card_divisors_prime_pow hp k]
    have hpow : ((p ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 2) = (p : ℝ) ^ ((5 : ℝ) / 2 * k) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
    rw [hpow]
    exact_mod_cast h
  | zero => simp [cuspCoefficient_zero]
  | one => simp [cuspCoefficient_one]
  | coprime a b _ _ hab iha ihb =>
    rw [cuspCoefficient_mul_coprime hab, norm_mul, Nat.Coprime.card_divisors_mul hab, Nat.cast_mul,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    calc ‖cuspCoefficient a‖ * ‖cuspCoefficient b‖ ≤
        ((a.divisors.card : ℝ) * (a : ℝ) ^ ((5 : ℝ) / 2)) *
          ((b.divisors.card : ℝ) * (b : ℝ) ^ ((5 : ℝ) / 2)) :=
          mul_le_mul iha ihb (norm_nonneg _) (by positivity)
      _ = _ := by ring

private theorem summable_divisor_count {t : ℝ} (ht : 1 < t) :
    Summable (fun n : ℕ => ‖LSeries.term (fun n => (n.divisors.card : ℂ)) t n‖) := by
  have hz : LSeriesSummable ↗(ArithmeticFunction.zeta : ArithmeticFunction ℂ) t := by
    refine (LSeriesSummable_congr _ fun {n} _ => ?_).mp
      (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr (by simpa using ht))
    simp
  have hm := ArithmeticFunction.LSeriesSummable_mul hz hz
  have hcongr : LSeriesSummable (fun n => (n.divisors.card : ℂ)) t := by
    refine (LSeriesSummable_congr _ fun {n} _ => ?_).mp hm
    have e : (ζ * ζ : ArithmeticFunction ℕ) = σ 0 := by
      rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
    rw [← ArithmeticFunction.natCoe_mul, ArithmeticFunction.natCoe_apply, e,
      ArithmeticFunction.sigma_zero_apply]
  exact hcongr.norm

private theorem cuspCharacter_norm_le (n : ℕ) : ‖cuspCharacter n‖ ≤ 1 := by
  have h : ∀ x : ZMod 4, ZMod.χ₄ x = 0 ∨ ZMod.χ₄ x = 1 ∨ ZMod.χ₄ x = -1 := by decide
  rcases h (n : ZMod 4) with h | h | h <;> simp [cuspCharacter, h]

private theorem norm_term_le_divisor (hRP : RamanujanPeterssonGeneral.Statement) {a : ℕ → ℂ}
    (ha : ∀ n, ‖a n‖ ≤ ‖cuspCoefficient n‖) {s : ℂ} (n : ℕ) :
    ‖LSeries.term a s n‖ ≤
      ‖LSeries.term (fun n => (n.divisors.card : ℂ)) ((s.re - 5 / 2 : ℝ) : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · rfl
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [Complex.norm_natCast, Complex.ofReal_re, Real.rpow_sub hpos, div_div_eq_mul_div]
  gcongr
  exact (ha n).trans (cuspCoefficient_divisor_bound hRP n)

private theorem summable_of_bound (hRP : RamanujanPeterssonGeneral.Statement) {a : ℕ → ℂ}
    (ha : ∀ n, ‖a n‖ ≤ ‖cuspCoefficient n‖) {s : ℂ} (hs : 7 / 2 < s.re) :
    Summable (fun n => ‖LSeries.term a s n‖) :=
  (summable_divisor_count (t := s.re - 5 / 2) (by linarith)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_term_le_divisor hRP ha)

private theorem hasSum_of_bound (hRP : RamanujanPeterssonGeneral.Statement) {a : ℕ → ℂ}
    (ha : ∀ n, ‖a n‖ ≤ ‖cuspCoefficient n‖) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h4 : ∀ s : ℂ, 4 < s.re → LSeries a s = F s) {s : ℂ} (hs : 7 / 2 < s.re) :
    HasSum (LSeries.term a s) (F s) := by
  let U : Set ℂ := {s | 7 / 2 < s.re}
  have habs : LSeries.abscissaOfAbsConv a ≤ ((7 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      (summable_of_bound hRP ha (s := y) (by simpa using hy)).of_norm
  have hsub : U ⊆ {s | LSeries.abscissaOfAbsConv a < s.re} := fun z hz =>
    lt_of_le_of_lt habs (by exact_mod_cast hz)
  have hL := (LSeries_analyticOnNhd a).mono hsub
  have hFa : AnalyticOnNhd ℂ F U :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF).mono (Set.subset_univ _)
  have hU : IsPreconnected U := (convex_halfSpace_re_gt (7 / 2 : ℝ)).isPreconnected
  have h5 : (5 : ℂ) ∈ U := by show (7 / 2 : ℝ) < (5 : ℂ).re; norm_num
  have hev : LSeries a =ᶠ[𝓝 (5 : ℂ)] F := by
    have h : {s : ℂ | 4 < s.re} ∈ 𝓝 (5 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact Filter.mem_of_superset h fun z hz => h4 z hz
  have heq := hL.eqOn_of_preconnected_of_eventuallyEq hFa hU h5 hev
  rw [← heq hs]
  exact (summable_of_bound hRP ha hs).of_norm.hasSum

/-- Under the hypothesis `hRP`, the Dirichlet series of `g` and of its twist converge absolutely
for `Re s > 7/2` and sum to `cuspL s` and `cuspLTwist s`. -/
theorem cusp_dirichlet_abscissa (hRP : RamanujanPeterssonGeneral.Statement) {s : ℂ}
    (hs : 7 / 2 < s.re) :
    Summable (fun n => ‖LSeries.term cuspCoefficient s n‖) ∧
    Summable (fun n => ‖LSeries.term (fun n => cuspCharacter n * cuspCoefficient n) s n‖) ∧
    HasSum (LSeries.term cuspCoefficient s) (cuspL s) ∧
    HasSum (LSeries.term (fun n => cuspCharacter n * cuspCoefficient n) s) (cuspLTwist s) := by
  have ha : ∀ n, ‖cuspCoefficient n‖ ≤ ‖cuspCoefficient n‖ := fun _ => le_rfl
  have hb : ∀ n, ‖cuspCharacter n * cuspCoefficient n‖ ≤ ‖cuspCoefficient n‖ := fun n => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cuspCharacter_norm_le n)
  exact ⟨summable_of_bound hRP ha hs, summable_of_bound hRP hb hs,
    hasSum_of_bound hRP ha cuspL_entire (fun _ h => cuspL_dirichlet h) hs,
    hasSum_of_bound hRP hb cuspLTwist_entire (fun _ h => cuspLTwist_dirichlet h) hs⟩

end
end PersymmetricExtremals.Chains.SineContinuum
