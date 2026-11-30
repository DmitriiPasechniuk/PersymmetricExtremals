import PersymmetricExtremals.Finite.SemiIterative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace PersymmetricExtremals

open Real Polynomial
open scoped BigOperators

noncomputable section

/-- The three bounds in (1.4), with the prescribed sorted eigenvalues of the
Jacobi matrix. -/
def ChebyshevEdgeAtOne {n : ℕ} (J : Chains.Jacobi (n + 1)) (ζ : Fin (n + 1) → ℝ)
    (C₀ : ℝ) : Prop :=
  Antitone ζ ∧ (∀ k, ζ k ∈ Set.Ioo (-1) 1) ∧
    J.matrix.charpoly = (∏ k, (X - Polynomial.C (ζ k))) ∧
    1 ≤ C₀ ∧
    ((n : ℝ) + 1)^2 / C₀ ≤ J.green.trace ∧
    J.green.trace ≤ C₀ * ((n : ℝ) + 1)^2 ∧
    |(1 - ζ 0) * J.green.trace - π^2 / 8| ≤ C₀ / ((n : ℝ) + 1) ∧
    ∀ k, |sqrt ((1 - ζ 0) / (1 - ζ k)) - 1 / (2 * (k.val : ℝ) + 1)| ≤
      C₀ / ((n : ℝ) + 1)

theorem ChebyshevEdgeAtOne.bulk_bound {n : ℕ} {J : Chains.Jacobi (n + 1)}
    {ζ : Fin (n + 1) → ℝ} {C₀ : ℝ} (h : ChebyshevEdgeAtOne J ζ C₀)
    (τ : ℝ) (hτ : 0 < τ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => τ * ((n : ℝ)+1) ≤ k.val),
      (1 - ζ 0) / (1 - ζ k)) ≤ (C₀ + τ⁻¹)^2 / ((n : ℝ)+1) := by
  let r : ℝ := (n : ℝ)+1
  let s := Finset.univ.filter (fun k : Fin (n + 1) => τ * r ≤ k.val)
  have hr : 0 < r := by dsimp [r]; positivity
  have hk (k : Fin (n + 1)) (hm : k ∈ s) :
      (1 - ζ 0) / (1 - ζ k) ≤ ((C₀ + τ⁻¹)/r)^2 := by
    have hv := (Finset.mem_filter.mp hm).2
    have hFrac : 1 / (2 * (k.val : ℝ)+1) ≤ τ⁻¹/r := by
      rw [← one_div, div_div]
      apply one_div_le_one_div_of_le (mul_pos hτ hr)
      linarith [Nat.cast_nonneg (α := ℝ) k.val]
    have hroot := (sub_le_iff_le_add.mp ((le_abs_self _).trans (h.2.2.2.2.2.2.2 k)))
    have hpos : 0 ≤ (1 - ζ 0) / (1 - ζ k) :=
      div_nonneg (sub_nonneg.mpr (h.2.1 0).2.le) (sub_nonneg.mpr (h.2.1 k).2.le)
    have hbound : sqrt ((1 - ζ 0) / (1 - ζ k)) ≤ (C₀ + τ⁻¹)/r := by
      rw [add_div]
      linarith only [hroot, hFrac]
    rw [← sq_sqrt hpos]
    exact pow_le_pow_left₀ (sqrt_nonneg _) hbound _
  change (∑ k ∈ s, _) ≤ _
  calc
    _ ≤ ∑ _ ∈ s, ((C₀ + τ⁻¹)/r)^2 := Finset.sum_le_sum hk
    _ = s.card * ((C₀ + τ⁻¹)/r)^2 := by simp [nsmul_eq_mul]
    _ ≤ r * ((C₀ + τ⁻¹)/r)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have := Finset.card_le_univ s
      simpa [r] using (show (s.card : ℝ) ≤ ↑(Fintype.card (Fin (n + 1))) by exact_mod_cast this)
    _ = _ := by
      change r * ((C₀ + τ⁻¹)/r)^2 = (C₀ + τ⁻¹)^2/r
      field_simp [hr.ne']

private theorem sin_error_quadratic {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    0 ≤ x - sin x ∧ x - sin x ≤ x^2 := by
  have h : x ≤ 6 := by linarith [pi_lt_four]
  have he : x - sin x ≤ x^3 / 6 := by linarith [sin_ge_sub_cube hx]
  refine ⟨sub_nonneg.mpr (sin_le hx), he.trans ?_⟩
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)]

private theorem sin_ratio_error {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ π / 2) :
    |sin x / sin y - x / y| ≤ π * x := by
  have hy0 := hx.trans_le hxy
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith [pi_pos])
  have hm : y ≤ (π / 2) * sin y := by
    have h := mul_le_mul_of_nonneg_left (mul_le_sin hy0.le hy) (by positivity : 0 ≤ π / 2)
    convert h using 1
    field_simp [pi_ne_zero]
  have h1 := (sin_error_quadratic hx.le (hxy.trans hy)).2
  have h2 := (sin_error_quadratic hy0.le hy).2
  have heq : sin x / sin y - x / y =
      (sin x - x) / sin y + (x * (y - sin y)) / (y * sin y) := by
    field_simp [hy0.ne', hs.ne']
    ring
  have h₁ : |(sin x - x) / sin y| ≤ (π / 2) * x := by
    rw [abs_div, abs_of_pos hs, abs_of_nonpos (sub_nonpos.mpr (sin_le hx.le))]
    apply (div_le_iff₀ hs).mpr
    have hxy' := mul_le_mul_of_nonneg_left hxy hx.le
    have hm' := mul_le_mul_of_nonneg_left hm hx.le
    linarith [h1, hxy', hm']
  have h₂ : |(x * (y - sin y)) / (y * sin y)| ≤ (π / 2) * x := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hx.le (sub_nonneg.mpr (sin_le hy0.le)))
      (mul_nonneg hy0.le hs.le))]
    apply (div_le_iff₀ (mul_pos hy0 hs)).mpr
    have hh := mul_le_mul_of_nonneg_left hm (mul_nonneg hx.le hy0.le)
    have hh' := mul_le_mul_of_nonneg_left h2 hx.le
    linarith
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem articleNodes_chebyshev_cos (n : ℕ) :
    (articleNodes (-1/2) (by norm_num) (n + 1)).value =
      fun i : Fin (n + 1) => cos ((2 * (i.val : ℝ) + 1) * π / (2 * (n + 1))) := by
  let t (i : Fin (n + 1)) := (2 * (i.val : ℝ) + 1) * π / (2 * ((n : ℝ) + 1))
  have hmem (i : Fin (n + 1)) : t i ∈ Set.Icc 0 π := by
    refine ⟨by dsimp [t]; positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    have hi' : (i.val : ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
    have h : 2 * (i.val : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right h pi_pos.le]
  have hs : StrictMono t := by
    intro i j hij
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
    nlinarith [mul_pos (sub_pos.mpr hij') pi_pos]
  apply ((articleNodes (-1/2) (by norm_num) (n + 1)).strictAnti.range_inj_of_wellFoundedGT
    (fun i j hij => strictAntiOn_cos (hmem i) (hmem j) (hs hij))).mp
  rw [← closedFiber_spectrum (by norm_num) (semiIterative (n + 1))]
  exact semiIterative_spectrum n

theorem chebyshev_edge_for_closedFiber {n : ℕ}
    (J : closedFiber (-1/2) (by norm_num) (n + 1)) :
    let S := articleNodes (-1/2) (by norm_num) (n + 1)
    J.val.green.trace = ((n : ℝ) + 1)^2 ∧
    ChebyshevEdgeAtOne J.val S.value (1 + π^2 + π^3) ∧
    |(1 - S.value 0) * J.val.green.trace - π^2 / 8| ≤
      (π^4 / 384) / ((n : ℝ) + 1)^2 ∧
    (0 < n → (1 / 12 : ℝ) / ((n : ℝ) + 1) ≤
      |sqrt ((1 - S.value 0) / (1 - S.value (Fin.last n))) - 1 / (2 * (n : ℝ) + 1)|) := by
  let r : ℝ := (n : ℝ) + 1
  let x := π / (4 * r)
  let y (i : Fin (n + 1)) := (2 * (i.val : ℝ) + 1) * π / (4 * r)
  let S := articleNodes (-1/2) (by norm_num) (n + 1)
  let c := 1 + π^2 + π^3
  have hr : 0 < r := by dsimp [r]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hy (i : Fin (n + 1)) : x ≤ y i ∧ y i ≤ π / 2 := by
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    constructor
    · apply (div_le_div_iff_of_pos_right (by positivity)).mpr
      nlinarith [mul_nonneg hi0 pi_pos.le]
    · apply (div_le_iff₀ (by positivity)).mpr
      dsimp [r]
      have h : 2 * (i.val : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right h pi_pos.le]
  have hc : 1 ≤ c := by dsimp [c]; nlinarith [pow_nonneg pi_pos.le 3, sq_nonneg π]
  have htrace : J.val.green.trace = r^2 := by rw [closedFiber_trace (by norm_num) J]; push_cast; ring
  have hS (i : Fin (n + 1)) : 1 - S.value i = 2 * sin (y i)^2 := by
    dsimp only [S]
    rw [articleNodes_chebyshev_cos]
    change 1 - cos ((2 * (i.val : ℝ) + 1) * π / (2 * ((n : ℝ) + 1))) = _
    rw [show (2 * (i.val : ℝ) + 1) * π / (2 * ((n : ℝ) + 1)) = 2 * y i by
      dsimp [y]; field_simp [hr.ne']; ring, cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (y i)]
  have hzero : y 0 = x := by simp [y, x]
  have hratio (i : Fin (n + 1)) :
      sqrt ((1 - S.value 0) / (1 - S.value i)) = sin x / sin (y i) := by
    have hsx := sin_nonneg_of_nonneg_of_le_pi hx.le (by linarith [(hy 0).1, (hy 0).2, pi_pos])
    have hsy := sin_nonneg_of_nonneg_of_le_pi (hx.le.trans (hy i).1) (by linarith [(hy i).2, pi_pos])
    rw [hS, hS, hzero, show (2 * sin x^2) / (2 * sin (y i)^2) = (sin x / sin (y i))^2 by
      rw [div_pow]; ring, sqrt_sq (div_nonneg hsx hsy)]
  refine ⟨htrace, ⟨S.strictAnti.antitone, articleNodes_interval (by norm_num), J.property,
    hc, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [htrace]
    exact div_le_self (sq_nonneg _) hc
  · rw [htrace]
    exact le_mul_of_one_le_left (sq_nonneg _) hc
  · rw [htrace, hS, hzero]
    have ha : π^2 / 8 = 2*r^2*x^2 := by dsimp [x]; field_simp [hr.ne']; ring
    have hsin := sin_nonneg_of_nonneg_of_le_pi hx.le (by linarith [(hy 0).1, (hy 0).2, pi_pos])
    have hle := sin_le hx.le
    have hsub := (sin_error_quadratic hx.le ((hy 0).1.trans (hy 0).2)).2
    rw [ha, abs_of_nonpos (by
      have hh := pow_le_pow_left₀ hsin hle 2
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg r)])]
    have hmul := mul_le_mul hsub (by linarith : x + sin x ≤ 2*x)
      (by positivity) (sq_nonneg x)
    calc
      _ ≤ 4 * r^2 * x^3 := by
        have hh := mul_le_mul_of_nonneg_left hmul (sq_nonneg r)
        nlinarith
      _ = π^3 / 16 / r := by dsimp [x]; field_simp [hr.ne']; ring
      _ ≤ c / r := by
        apply div_le_div_of_nonneg_right _ hr.le
        dsimp [c]
        nlinarith [pow_nonneg pi_pos.le 3, sq_nonneg π]
  · intro i
    have hangle : x / y i = 1 / (2 * (i.val : ℝ) + 1) := by
      dsimp [x, y]
      have h : 0 < 2 * (i.val : ℝ) + 1 := by positivity
      field_simp [pi_ne_zero, hr.ne', h.ne']
    rw [hratio, ← hangle]
    calc
      _ ≤ π * x := sin_ratio_error hx (hy i).1 (hy i).2
      _ = (π^2 / 4) / r := by dsimp [x]; field_simp [hr.ne']
      _ ≤ c / r := by
        apply div_le_div_of_nonneg_right _ hr.le
        dsimp [c]
        nlinarith [pow_nonneg pi_pos.le 3, sq_nonneg π]
  · rw [htrace, hS, hzero]
    have ha : π^2 / 8 = 2*r^2*x^2 := by dsimp [x]; field_simp [hr.ne']; ring
    have hs := sin_nonneg_of_nonneg_of_le_pi hx.le (by linarith [(hy 0).1, (hy 0).2, pi_pos])
    have hl := sin_le hx.le
    rw [ha, abs_of_nonpos (by
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hl 2) (sq_nonneg r)])]
    calc
      _ = 2*r^2 * ((x - sin x)*(x + sin x)) := by ring
      _ ≤ 2*r^2 * ((x^3/6)*(2*x)) := by
        have h := sin_ge_sub_cube hx.le
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) (by positivity)
      _ = (π^4 / 384) / r^2 := by dsimp [x]; field_simp [hr.ne']; ring
  · intro hn
    have hr₂ : 2 ≤ r := by
      have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
      dsimp [r]
      linarith
    have hyLast : y (Fin.last n) = π / 2 - x := by
      dsimp [y, x, r]
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      ring
    have htan : x ≤ tan x := by
      apply le_tan hx.le
      change π / (4*r) < π/2
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hr₂ pi_pos.le, pi_pos]
    rw [hratio, hyLast, sin_pi_div_two_sub, ← tan_eq_sin_div_cos]
    have hden : 0 < 2*(n : ℝ) + 1 := by positivity
    have hb : r / (2*(n : ℝ) + 1) ≤ 2/3 := by
      apply (div_le_iff₀ hden).mpr
      dsimp [r] at hr₂ ⊢
      linarith
    apply le_trans _ (le_abs_self _)
    apply le_trans _ (sub_le_sub_right htan _)
    have he : x * r = π/4 := by dsimp [x]; field_simp [hr.ne']
    apply (le_of_mul_le_mul_right _ hr)
    rw [div_mul_cancel₀ _ hr.ne', sub_mul, he]
    linarith [pi_gt_three, show 1 / (2*(n : ℝ) + 1) * r ≤ 2/3 by
      rwa [mul_comm, mul_one_div]]

end
end PersymmetricExtremals
