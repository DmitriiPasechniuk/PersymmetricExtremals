import PersymmetricExtremals.Jacobi.AppendixChristoffelLocalRates
import PersymmetricExtremals.Jacobi.AppendixChristoffelCutoffRates
import PersymmetricExtremals.Finite.ChristoffelTaylorTransfer

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The weighted Taylor estimate for either minimizer, with a smooth
cutoff having the two quantitative derivative bounds. -/
theorem appendix_christoffel_weighted_taylor_rate {β : ℝ} (hβ : -1<β) {target : Bool}
    (hPolynomials : AppendixChristoffelPolynomialBounds hβ target)
    {L A : ℝ} (hL : 0<L) (hA : 0<A) (H : ℕ → ℝ → ℝ)
    (hH : ∀ n : ℕ, ContDiff ℝ 2 (H n) ∧ ∀ x≤1,
      |deriv (H n) x|+|deriv (deriv (H n)) x|≤A*(1+log ((n:ℝ)+1))/((n:ℝ)+1)^2) :
    ∃ C>0, ∀ n m : ℕ, 0<m → m≤n → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M := appendixChristoffelMeasure hβ n target
      let y := M.node 0
      let Λ := M.christoffelValue m y
      let R := M.christoffelMinimizer m y
      Λ≤L/(m:ℝ)^2 →
      |(∑ i, M.weight i*H n (M.node i)*(R.eval (M.node i))^2)-H n y*Λ|≤
        C*Λ*(1+log N)/(N^2*m) := by
  obtain ⟨B,hB,hBounds⟩ := appendix_christoffel_polynomial_bounds hβ hPolynomials
  have hB₀ : 0<B := zero_lt_one.trans_le hB
  let U := 4*B^2
  have hU : 0<U := by unfold U; positivity
  let C := B*A*U*(1+B)*L
  refine ⟨C,by unfold C; positivity,?_⟩
  intro n m hm hmN hmHalf N M y Λ R hUpper
  let D := A*(1+log N)/N
  have hN₁ : 1≤N := by unfold N; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hN : 0<N := zero_lt_one.trans_le hN₁
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hRho : 0<1+log N := add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hN₁)
  have hD : 0<D := div_pos (mul_pos hA hRho) hN
  have hNodes (i : Fin (n+1)) : M.node i≤1 := by
    cases target
    · exact (shiftedNode_lt_one hβ i).le
    · exact (articleNodes_interval hβ i).2.le
  obtain ⟨hCD,hRates⟩ := hH n
  have hEq : A*(1+log N)/N^2=D/N := by unfold D; ring
  have hFirst : |deriv (H n) y|≤D/N := by
    have h := hRates y (hNodes 0)
    change _ ≤ A*(1+log N)/N^2 at h
    rw [hEq] at h
    linarith only [h,abs_nonneg (deriv (deriv (H n)) y)]
  have hSecond (x : ℝ) (hx : x<1) : |deriv (deriv (H n)) x|≤D/N := by
    have h := hRates x hx.le
    change _ ≤ A*(1+log N)/N^2 at h
    rw [hEq] at h
    linarith only [h,abs_nonneg (deriv (H n) x)]
  have hP := hBounds n m hm hmN hmHalf
  have hTop (j : ℕ) (hj : j≤m) : ((normalizedLeading M.reconstructed j).eval y)^2≤U*m := by
    have h := (hP.2 0 ((shiftedNodes hβ n).value 0) left_mem_uIcc j hj).2.2
    have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow (2*B),sq_sqrt hmR.le] at ht
    exact ht.trans_eq (by unfold U; ring)
  have hTaylor := M.christoffel_taylor_small_cutoff hm hmN y (hNodes 0) hNodes hD hB₀ hU hL
    (H n) hCD hFirst hSecond hP.1 (hTop m le_rfl) (hTop (m-1) (Nat.sub_le _ _)) hUpper
  change _ ≤ (B*D*U*(1+B)*L)*Λ/(N*m) at hTaylor
  exact hTaylor.trans_eq (by unfold C D; ring)

/-- Taylor's estimate with the reciprocal cutoff, centered at the
model top node as used in the lower comparison. -/
theorem appendix_christoffel_inverse_taylor_rate {β : ℝ} (hβ : -1<β)
    (hPolynomials : AppendixCanonicalChristoffelBounds hβ) {L : ℝ} (hL : 0<L) :
    ∃ C>0, ∀ n m : ℕ, 0<m → m≤n → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M := appendixTargetMeasure hβ n
      let y := M.node 0
      let y₀ := (shiftedNodes hβ n).value 0
      let Λ := M.christoffelValue m y
      let R := M.christoffelMinimizer m y
      let G := appendixSmoothedCutoffProduct hβ n
      Λ≤L/(m:ℝ)^2 →
      |(∑ i, M.weight i*(R.eval (M.node i))^2/(G (M.node i)))-Λ/G y₀|≤
        C*Λ*(1+log N)/(N^2*m) := by
  let H (n : ℕ) (x : ℝ) := (appendixSmoothedCutoffProduct hβ n x)⁻¹
  obtain ⟨A,hA,hCutoff⟩ := appendix_christoffel_inverse_cutoff_bounds hβ
  obtain ⟨B,hB,hTop⟩ := appendix_christoffel_top_cutoff_ratio hβ
  obtain ⟨d,hd,hLower⟩ := appendix_smoothed_cutoff_uniform_lower hβ
  have hH (n : ℕ) : ContDiff ℝ 2 (H n) ∧ ∀ x≤1,
      |deriv (H n) x|+|deriv (deriv (H n)) x|≤A*(1+log ((n:ℝ)+1))/((n:ℝ)+1)^2 := by
    refine ⟨(hCutoff n).1,?_⟩
    intro x hx
    have h := (hCutoff n).2 x hx
    change |H n x-1|+|deriv (H n) x|+|deriv (deriv (H n)) x|≤_ at h
    linarith only [h,abs_nonneg (H n x-1)]
  obtain ⟨D,hD,hTaylor⟩ := appendix_christoffel_weighted_taylor_rate hβ hPolynomials hL hA H hH
  refine ⟨D+B/d,by positivity,?_⟩
  intro n m hm hmN hmHalf N M y y₀ Λ R G hUpper
  have hN₁ : 1≤N := by unfold N; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hN : 0<N := zero_lt_one.trans_le hN₁
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hmN' : (m:ℝ)≤N := by
    unfold N
    have h : (m:ℝ)≤n := by exact_mod_cast hmN
    linarith only [h]
  have hΛ : 0<Λ := inv_pos_of_pos (M.christoffelKernel_pos hm y)
  have hy : y≤1 := (articleNodes_interval hβ (0:Fin (n+1))).2.le
  have hg : 0<G y := appendix_smoothed_cutoff_all_sizes_pos hβ n y
  have hg₀ : 0<G y₀ := appendix_smoothed_cutoff_all_sizes_pos hβ n y₀
  have hρ : 0≤1+log N := add_nonneg zero_le_one (log_nonneg hN₁)
  have hAlt : (G y)⁻¹-(G y₀)⁻¹= -(G y/G y₀-1)/(G y) := by
    field_simp [hg.ne',hg₀.ne']
    ring
  have hRatio : |(G y)⁻¹-(G y₀)⁻¹|≤(B/d)*(1+log N)/(N^2*m) := by
    rw [hAlt,abs_div,abs_neg,abs_of_pos hg]
    calc
      _ ≤ (B*(1+log N)/N^7)/(G y) := div_le_div_of_nonneg_right (hTop n) hg.le
      _ ≤ (B*(1+log N)/N^7)/d := div_le_div_of_nonneg_left (by positivity) hd (hLower n y hy)
      _ = (B/d)*(1+log N)/N^7 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have h₁ : N^2*m≤N^2*N := mul_le_mul_of_nonneg_left hmN' (sq_nonneg N)
        have h₂ := pow_le_pow_right₀ hN₁ (show (3:ℕ)≤7 by omega)
        nlinarith only [h₁,h₂])
  let S := ∑ i, M.weight i*(R.eval (M.node i))^2/(G (M.node i))
  have hEq : S=∑ i, M.weight i*H n (M.node i)*(R.eval (M.node i))^2 := by
    unfold S
    exact Finset.sum_congr rfl (fun _ _ => by unfold H; ring)
  have hBound : |S-(G y)⁻¹*Λ|≤D*Λ*(1+log N)/(N^2*m) := by
    rw [hEq]
    exact hTaylor n m hm hmN hmHalf hUpper
  change |S-Λ/G y₀|≤_
  rw [show S-Λ/G y₀=(S-(G y)⁻¹*Λ)+((G y)⁻¹-(G y₀)⁻¹)*Λ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hΛ]
  exact (add_le_add hBound (mul_le_mul_of_nonneg_right hRatio hΛ.le)).trans_eq (by ring)

end
end PersymmetricExtremals
