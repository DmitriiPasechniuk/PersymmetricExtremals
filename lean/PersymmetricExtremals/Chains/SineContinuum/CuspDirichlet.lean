import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.Basic
import PersymmetricExtremals.Chains.SineContinuum.CuspCoefficientBound

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter
open scoped Real Topology

noncomputable section

/-- The Fourier coefficients of the character twist from §1.3. -/
def cuspTwistedCoefficient (n : ℕ) : ℂ := cuspCharacter n * cuspCoefficient n

private theorem cuspTwistedCoefficient_even (k : ℕ) : cuspTwistedCoefficient (2 * k) = 0 := by
  simp [cuspTwistedCoefficient, cuspCoefficient_even]

private theorem cuspTwistedCoefficient_norm (n : ℕ) :
    ‖cuspTwistedCoefficient n‖ = ‖cuspCoefficient n‖ := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show n = 2 * k by omega, cuspTwistedCoefficient_even, cuspCoefficient_even]
  · rw [show n = 2 * k + 1 by omega, cuspTwistedCoefficient, cuspCharacter_odd]
    simp

private theorem cuspNome_imaginary_pow (t : ℝ) (n : ℕ) :
    cuspNome (cuspImaginary t) ^ n = (Real.exp (-(2 * π * (n : ℝ)) * t) : ℂ) := by
  rw [cuspNome, cuspImaginary, ← Complex.exp_nat_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  calc
    _ = 2 * (π : ℂ) * n * t * I ^ 2 := by ring
    _ = _ := by rw [I_sq]; ring

private theorem hasSum_cusp_exp_of_odd {a : ℕ → ℂ} (ha : ∀ k, a (2 * k) = 0)
    {z : ℂ} (p : ℕ → ℝ) (t : ℝ)
    (h : HasSum (fun k : ℕ => a (2 * k + 1) * (Real.exp (-p (2 * k + 1) * t) : ℂ)) z) :
    HasSum (fun n : ℕ => a n * (Real.exp (-p n * t) : ℂ)) z := by
  let j (k : ℕ) := 2 * k + 1
  have hj : Function.Injective j := by intro k l h; dsimp [j] at h; omega
  refine (hj.hasSum_iff (fun n hn => ?_)).mp h
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show n = 2 * k by omega, ha, zero_mul]
  · exact (hn ⟨k, by dsimp [j]; omega⟩).elim

private theorem cuspG_axis_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => cuspCoefficient n * (Real.exp (-(2 * π * (n : ℝ)) * t) : ℂ))
      (cuspG (cuspImaginary t)) := by
  apply hasSum_cusp_exp_of_odd cuspCoefficient_even (fun n => 2 * π * (n : ℝ)) t
  exact (cuspG_hasSum (z := cuspImaginary t) (by simpa [cuspImaginary] using ht)).congr_fun
    (fun k => congrArg (cuspCoefficient (2 * k + 1) * ·) (cuspNome_imaginary_pow t _).symm)

private theorem cuspTwist_axis_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => cuspTwistedCoefficient n * (Real.exp (-(2 * π * (n : ℝ)) * t) : ℂ))
      (cuspTwist (cuspImaginary t)) := by
  apply hasSum_cusp_exp_of_odd cuspTwistedCoefficient_even (fun n => 2 * π * (n : ℝ)) t
  rw [cuspTwist_eq_shift (by simpa [cuspImaginary] using ht)]
  exact (cuspTwist_hasSum (z := cuspImaginary t) (by simpa [cuspImaginary] using ht)).congr_fun
    (fun k => congrArg (cuspTwistedCoefficient (2 * k + 1) * ·) (cuspNome_imaginary_pow t _).symm)

private theorem cusp_absMellin_summable {s : ℂ} (hs : 4 < s.re) :
    Summable (fun n : ℕ => ‖cuspCoefficient n‖ / (2 * π * (n : ℝ)) ^ s.re) := by
  obtain ⟨C, hC, hbound⟩ := cuspCoefficient_cube_bound
  have hs' : (3 : ℝ) - s.re < -1 := by linarith
  have hmaj := (Real.summable_nat_rpow.mpr hs').mul_left (C / (2 * π) ^ s.re)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hmaj
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [show cuspCoefficient 0 = 0 by simpa only [Nat.mul_zero] using cuspCoefficient_even 0,
      norm_zero, zero_div]
    positivity
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ C * (n : ℝ)^3 / (2 * π * (n : ℝ)) ^ s.re :=
        div_le_div_of_nonneg_right (hbound n hn) (by positivity)
      _ = (C / (2 * π)^s.re) * (n : ℝ)^((3 : ℝ) - s.re) := by
        have hn3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) := by norm_num
        rw [Real.mul_rpow (by positivity : 0 ≤ 2 * π) hn'.le, Real.rpow_sub hn', hn3]
        ring

private theorem normalized_mellin_hasSum_from_cusp {a : ℕ → ℂ} {F : ℝ → ℂ}
    {s : ℂ} (ha : a 0 = 0) (hs : 0 < s.re)
    (hF : ∀ t ∈ Ioi 0, HasSum (fun n : ℕ => a n * (Real.exp (-(2 * π * (n : ℝ)) * t) : ℂ)) (F t))
    (h_abs : Summable (fun n : ℕ => ‖a n‖ / (2 * π * (n : ℝ)) ^ s.re)) :
    HasSum (LSeries.term a s) ((2 * (π : ℂ)) ^ s * mellin F s / Gamma s) := by
  have hp (n : ℕ) : a n = 0 ∨ 0 < 2 * π * (n : ℝ) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact Or.inl ha
    · exact Or.inr (by positivity)
  have h := (hasSum_mellin hp hs hF h_abs).mul_left ((2 * (π : ℂ)) ^ s / Gamma s)
  rw [div_mul_eq_mul_div] at h
  refine h.congr_fun fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [ha]
  rw [LSeries.term_of_ne_zero hn.ne']
  have hπ : 0 < 2 * π := Real.two_pi_pos
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hs
  have hπs : ((2 * (π : ℂ)) ^ s) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hπ.ne'))
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hπ.le hn₀.le]
  push_cast
  field_simp

/-- The untwisted normalized Mellin transform agrees with the Dirichlet series
of the Fourier coefficients, with absolute convergence on this half-plane. -/
theorem cuspL_hasSum_dirichlet {s : ℂ} (hs : 4 < s.re) :
    HasSum (LSeries.term cuspCoefficient s) (cuspL s) :=
  normalized_mellin_hasSum_from_cusp (by simpa only [Nat.mul_zero] using cuspCoefficient_even 0)
    (by linarith) cuspG_axis_hasSum (cusp_absMellin_summable hs)

/-- The normalized Mellin transform of the twist agrees with the twisted
Dirichlet series, with absolute convergence on the same half-plane. -/
theorem cuspLTwist_hasSum_dirichlet {s : ℂ} (hs : 4 < s.re) :
    HasSum (LSeries.term cuspTwistedCoefficient s) (cuspLTwist s) :=
  normalized_mellin_hasSum_from_cusp (by simpa only [Nat.mul_zero] using cuspTwistedCoefficient_even 0)
    (by linarith) cuspTwist_axis_hasSum (by simpa only [cuspTwistedCoefficient_norm] using cusp_absMellin_summable hs)

theorem cuspL_dirichlet {s : ℂ} (hs : 4 < s.re) : LSeries cuspCoefficient s = cuspL s :=
  (cuspL_hasSum_dirichlet hs).tsum_eq

theorem cuspLTwist_dirichlet {s : ℂ} (hs : 4 < s.re) :
    LSeries cuspTwistedCoefficient s = cuspLTwist s :=
  (cuspLTwist_hasSum_dirichlet hs).tsum_eq

private theorem entire_of_eqOn_dirichlet_half_plane {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (heq : ∀ s : ℂ, 7 < s.re → f s = g s) : f = g := by
  refine (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hg) (z₀ := (8 : ℂ)) ?_
  have h : {s : ℂ | 7 < s.re} ∈ 𝓝 (8 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (8 : ℂ) ∈ {s : ℂ | 7 < s.re})
  exact Filter.mem_of_superset h heq

/-- The normalized untwisted transform is the unique entire continuation of
the Dirichlet series from the starting half-plane. -/
theorem cuspL_entire_unique {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ s : ℂ, 7 < s.re → f s = LSeries cuspCoefficient s) : f = cuspL :=
  entire_of_eqOn_dirichlet_half_plane hf cuspL_entire
    fun s hs => (h s hs).trans (cuspL_dirichlet (by linarith))

/-- The same uniqueness holds for the twist with the character modulo four. -/
theorem cuspLTwist_entire_unique {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ s : ℂ, 7 < s.re → f s = LSeries cuspTwistedCoefficient s) : f = cuspLTwist :=
  entire_of_eqOn_dirichlet_half_plane hf cuspLTwist_entire
    fun s hs => (h s hs).trans (cuspLTwist_dirichlet (by linarith))

end
end PersymmetricExtremals.Chains.SineContinuum
