import PersymmetricExtremals.Jacobi.AppendixChristoffelLower

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The two one-sided estimates yield the relative error at the top nodes. -/
theorem appendix_christoffel_relative_error {β : ℝ} (hβ : -1<β) {n m : ℕ}
    (hm : 0<m) {A B : ℝ} (hB : 0≤B) :
    let N := (n:ℝ)+1
    let M₀ := shiftedModelMeasure hβ n
    let M := appendixTargetMeasure hβ n
    let G := appendixSmoothedCutoffProduct hβ n
    let c := (appendixRawMass hβ n)⁻¹
    let Λ₀ := M₀.christoffelValue m (M₀.node 0)
    let Λ := M.christoffelValue m (M.node 0)
    Λ≤c*G (M₀.node 0)*Λ₀*(1+A/(N*m)) →
    Λ₀≤Λ*(1+B/(N*m))/(c*G (M₀.node 0)) →
      |appendixChristoffelError hβ n m|≤max A B/(N*m) := by
  intro N M₀ M G c Λ₀ Λ hUpper hLower
  let W := c*G (M₀.node 0)
  let q := Λ/(W*Λ₀)
  have hc : 0<c := inv_pos_of_pos (appendix_raw_mass_pos hβ n)
  have hW : 0<W := mul_pos hc (appendix_smoothed_cutoff_all_sizes_pos hβ n (M₀.node 0))
  have hΛ₀ : 0<Λ₀ := inv_pos_of_pos (M₀.christoffelKernel_pos hm (M₀.node 0))
  have hN : 0<N := by unfold N; positivity
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hNm : 0<N*m := mul_pos hN hmR
  have hU : q≤1+A/(N*m) := (div_le_iff₀ (mul_pos hW hΛ₀)).2 (hUpper.trans_eq (mul_comm _ _))
  have hL : 1≤q*(1+B/(N*m)) := by
    have h := (le_div_iff₀ hW).1 hLower
    calc
      _ ≤ (Λ*(1+B/(N*m)))/(W*Λ₀) := (le_div_iff₀ (mul_pos hW hΛ₀)).2
        (by rw [one_mul,mul_comm W Λ₀]; exact h)
      _ = _ := by unfold q; ring
  have hU' : q-1≤A/(N*m) := by linarith only [hU]
  have hL' : 1-q≤B/(N*m) := by
    by_cases hq : q≤1
    · have ht : q*(B/(N*m))≤B/(N*m) := mul_le_of_le_one_left (div_nonneg hB hNm.le) hq
      linarith only [hL,ht]
    · exact (sub_nonpos.mpr (lt_of_not_ge hq).le).trans (div_nonneg hB hNm.le)
  change |q-1|≤max A B/(N*m)
  rw [abs_le]
  have hA' := hU'.trans (div_le_div_of_nonneg_right (le_max_left A B) hNm.le)
  have hB' := hL'.trans (div_le_div_of_nonneg_right (le_max_right A B) hNm.le)
  exact ⟨by linarith only [hB'],hA'⟩

/-- The lower estimate upgrades the eventual upper estimate on the
measures to the all-size relative bound of A.14. -/
theorem appendix_christoffel_compare_from_upper {β : ℝ} (hβ : -1<β)
    (hPolynomials : AppendixCanonicalChristoffelBounds hβ)
    (hUpper : ∃ A L : ℝ, 0<A ∧ 0<L ∧ ∃ N₀≥(4:ℝ), ∀ n m : ℕ,
      N₀≤(n:ℝ)+1 → 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M₀ := shiftedModelMeasure hβ n
      let M := appendixTargetMeasure hβ n
      let G := appendixSmoothedCutoffProduct hβ n
      let c := (appendixRawMass hβ n)⁻¹
      let Λ₀ := M₀.christoffelValue m (M₀.node 0)
      let Λ := M.christoffelValue m (M.node 0)
      Λ≤c*G (M₀.node 0)*Λ₀*(1+A/(N*m)) ∧ Λ≤L/(m:ℝ)^2) :
    ∃ C>0, ∀ n m : ℕ, 0<m → m≤(n+1)/2+1 →
      |appendixChristoffelError hβ n m|≤C/(((n:ℝ)+1)*(m:ℝ)) := by
  obtain ⟨A,L,hA,hL,N₀,hN₀,hUpper⟩ := hUpper
  obtain ⟨C₁,C₂,D,B,hC₁,hC₂,hD,hB,P,hP,hLower⟩ := appendix_christoffel_lower hβ hPolynomials hL
  let n₁ := ⌈max N₀ P⌉₊
  refine appendix_christoffel_absorb_small_sizes hβ n₁ (max A B)
    (hA.trans_le (le_max_left _ _)) ?_
  intro n hn m hm hHalf
  have hNP : max N₀ P≤(n:ℝ)+1 := (Nat.le_ceil (max N₀ P)).trans (by
    have h : (n₁:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    linarith only [h])
  have hn₀ : N₀≤(n:ℝ)+1 := (le_max_left _ _).trans hNP
  have hPN : P≤(n:ℝ)+1 := (le_max_right _ _).trans hNP
  have hmR : (m:ℝ)≤((n:ℝ)+1)/2+1 := by
    have h : 2*m≤(n+1)+2 := by omega
    have h' : (2:ℝ)*(m:ℝ)≤(n:ℝ)+1+2 := by exact_mod_cast h
    linarith only [h']
  obtain ⟨hU,hL'⟩ := hUpper n m hn₀ hm hmR
  have hRev := hLower n m hPN hm hmR hL'
  exact appendix_christoffel_relative_error hβ hm hB.le hU hRev.2.2.2.2

end
end PersymmetricExtremals
