import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed

/-! The real series `σ₁` and `σ₂` and their elementary bounds.
Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Real
set_option backward.isDefEq.respectTransparency true

/--
The series `σ₁(q) = ∑_{j ≥ 0} q^(j(j+1))`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
def sigma₁ (q : ℝ) : ℝ := ∑' j : ℕ, q^(j*(j+1))
/--
The series `σ₂(q) = 1 + 2 ∑_{j ≥ 1} (-1)^j q^(j²)`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
def sigma₂ (q : ℝ) : ℝ := 1+2*∑' j : ℕ, (-1:ℝ)^(j+1)*q^((j+1)^2)

/--
Summability: `Summable (fun j : ℕ => q^(j*(j+1)))`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem sigma₁_summable {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) :
    Summable (fun j : ℕ => q^(j*(j+1))) := by
  apply (summable_geometric_of_lt_one hq hql).of_nonneg_of_le
  · intro j; exact pow_nonneg hq _
  · intro j
    exact pow_le_pow_of_le_one hq hql.le (by nlinarith : j ≤ j*(j+1))

/--
Summability: `Summable (fun j : ℕ => |(-1:ℝ)^(j+1)*q^((j+1)^2)|)`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem sigma₂_absolute {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) :
    Summable (fun j : ℕ => |(-1:ℝ)^(j+1)*q^((j+1)^2)|) := by
  apply ((summable_geometric_of_lt_one hq hql).mul_left q).of_nonneg_of_le
  · intro j; exact abs_nonneg _
  · intro j
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (pow_nonneg hq _)]
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq hql.le (by nlinarith : j+1 ≤ (j+1)^2)

/--
Summability: `Summable (fun j : ℕ => (-1:ℝ)^(j+1)*q^((j+1)^2))`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem sigma₂_summable {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) :
    Summable (fun j : ℕ => (-1:ℝ)^(j+1)*q^((j+1)^2)) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs] using sigma₂_absolute hq hql

/--
The bound `1 ≤ sigma₁ q`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem sigma₁_lower {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) : 1 ≤ sigma₁ q := by
  have h := (sigma₁_summable hq hql).le_tsum 0 (fun j _ => pow_nonneg hq (j*(j+1)))
  simpa only [Nat.zero_mul,pow_zero,sigma₁] using h

/--
The bound `sigma₁ q ≤ (1-q)⁻¹`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem sigma₁_upper {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) : sigma₁ q ≤ (1-q)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hq hql]
  exact (sigma₁_summable hq hql).tsum_le_tsum
    (fun j => pow_le_pow_of_le_one hq hql.le (by nlinarith : j ≤ j*(j+1)))
    (summable_geometric_of_lt_one hq hql)

/--
The bound `|sigma₂ q-1| ≤ 2*q/(1-q)`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem sigma₂_deviation {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) :
    |sigma₂ q-1| ≤ 2*q/(1-q) := by
  -- Use the identities/estimates `PersymmetricExtremals.Chains.SineContinuum.sigma₂_absolute` with the
  -- arguments shown in the proof.
  have h : (∑' j : ℕ, |(-1:ℝ)^(j+1)*q^((j+1)^2)|) ≤ q*(1-q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq hql,← (summable_geometric_of_lt_one hq hql).tsum_mul_left q]
    apply (sigma₂_absolute hq hql).tsum_le_tsum _ ((summable_geometric_of_lt_one hq hql).mul_left q)
    intro j
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (pow_nonneg hq _)]
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq hql.le (by nlinarith : j+1 ≤ (j+1)^2)
  have hn := norm_tsum_le_tsum_norm
    (f := fun j : ℕ => (-1:ℝ)^(j+1)*q^((j+1)^2))
    (by simpa only [Real.norm_eq_abs] using sigma₂_absolute hq hql)
  simp only [Real.norm_eq_abs] at hn
  unfold sigma₂
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*(q*(1-q)⁻¹) := mul_le_mul_of_nonneg_left (hn.trans h) (by norm_num)
    _ = _ := by ring

end
end PersymmetricExtremals.Chains.SineContinuum
