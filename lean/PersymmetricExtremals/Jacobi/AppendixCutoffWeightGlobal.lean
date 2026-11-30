import PersymmetricExtremals.Jacobi.AppendixCutoffFullBounds
import PersymmetricExtremals.Jacobi.AppendixCanonicalWeightEstimate
import PersymmetricExtremals.Jacobi.AppendixPolynomialGeometry

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

theorem appendix_smoothed_cutoff_uniform_lower {β : ℝ} (hβ : -1<β) :
    ∃ c > (0:ℝ), ∀ n : ℕ, ∀ x : ℝ, x≤1 → c≤appendixSmoothedCutoffProduct hβ n x := by
  obtain ⟨A,hA,hRate⟩ := appendix_smoothed_cutoff_bound hβ
  have hFixed (n : ℕ) : ∃ c > (0:ℝ), ∀ x : ℝ, x≤1 → c≤appendixSmoothedCutoffProduct hβ n x := by
    let G := appendixSmoothedCutoffProduct hβ n
    have hGC : Continuous G := (appendix_smoothed_cutoff_contDiff_all_sizes hβ n).continuous
    obtain ⟨y,hy,hMin⟩ := (isCompact_Icc (a := (3/8:ℝ)) (b := 1)).exists_isMinOn
      (nonempty_Icc.2 (by norm_num)) hGC.continuousOn
    have hP : 0<G y := appendix_smoothed_cutoff_all_sizes_pos hβ n y
    refine ⟨min 1 (G y),lt_min zero_lt_one hP,?_⟩
    intro x hx
    by_cases hx₀ : x≤3/8
    · rw [appendix_smoothed_cutoff_constant_left hβ n hx₀]
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (hMin ⟨le_of_not_ge hx₀,hx⟩)
  choose q hq hLower using hFixed
  let m := ⌈2*A⌉₊
  let D := 2+∑ j ∈ Finset.range m, (q j)⁻¹
  have hD : (2:ℝ)≤D := le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => (inv_pos_of_pos (hq j)).le)
  have hPos : 0<D := zero_lt_two.trans_le hD
  refine ⟨D⁻¹,inv_pos_of_pos hPos,?_⟩
  intro n x hx
  by_cases hn : m≤n
  · let N := (n:ℝ)+1
    have hN : 0<N := by dsimp only [N]; positivity
    have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hL : 2*A≤N := (Nat.le_ceil _).trans
      ((by exact_mod_cast hn : (m:ℝ)≤n).trans (le_add_of_nonneg_right zero_le_one))
    have hB : A*(1+log N)/N^2≤1/2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hN)).mpr
      have hh := mul_le_mul_of_nonneg_right hL hN.le
      have hh' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hN) hA.le
      nlinarith only [hh,hh']
    have hG := (hRate n x hx).trans hB
    have hOne : (1/2:ℝ)≤appendixSmoothedCutoffProduct hβ n x := by
      have H := (neg_le_abs (appendixSmoothedCutoffProduct hβ n x-1)).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans
          ((le_add_of_nonneg_right (abs_nonneg _)).trans hG))
      linarith only [H]
    exact (inv_anti₀ zero_lt_two hD).trans (by rw [← one_div]; exact hOne)
  · have hQ : (q n)⁻¹≤D :=
      ((Finset.single_le_sum (f := fun j => (q j)⁻¹) (fun j _ => (inv_pos_of_pos (hq j)).le)
        (Finset.mem_range.mpr (lt_of_not_ge hn))).trans (le_add_of_nonneg_left zero_le_two))
    have H := inv_anti₀ (inv_pos_of_pos (hq n)) hQ
    rw [inv_inv] at H
    exact H.trans (hLower n x hx)

private theorem appendix_weight_ratio_sub_one_near {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let κ := (appendixPairEdgeIndex i:ℝ)
      let θ := (shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i
      |θ-1|≤C*log (2+κ)/κ^2 := by
  obtain ⟨A,hA,hA15⟩ := appendix_weight_log_sum hβ
  obtain ⟨D,hD,hUniform⟩ := appendix_gap_ratio_uniform hβ
  refine ⟨exp D*A,mul_pos (exp_pos _) hA,?_⟩
  intro n i
  let θ := (shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i
  let κ := (appendixPairEdgeIndex i:ℝ)
  have hκ : κ=min ((i.val:ℝ)+1) (appendixFarIndex i:ℝ) := by
    dsimp only [κ,appendixPairEdgeIndex]
    rw [Nat.cast_min,Nat.cast_succ]
  obtain ⟨hLo,hUp⟩ := hUniform n i
  have hθ : 0<θ := (exp_pos _).trans_le hLo
  have hL : log θ≤D := by apply exp_le_exp.mp; rw [exp_log hθ]; exact hUp
  have hExp := appendix_exp_sub_one_bound hD.le hL
  rw [exp_log hθ] at hExp
  change |θ-1|≤(exp D*A)*log (2+κ)/κ^2
  rw [hκ]
  exact (hExp.trans (mul_le_mul_of_nonneg_left (hA15 n i) (exp_pos _).le)).trans_eq (by ring)

/-- The global bound on the cutoff factor, before the harmless logarithmic normalization. -/
theorem appendix_cutoff_weight_global_plus {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let N := (n:ℝ)+1
      let κ := (appendixPairEdgeIndex i:ℝ)
      |appendixCutoffWeightFactor hβ i-1|≤C*(log (2+κ)/κ^2+(1+log N)/N^2) := by
  obtain ⟨A,hA,hTheta⟩ := appendix_weight_ratio_sub_one_near hβ
  obtain ⟨B,hB,hG⟩ := appendix_smoothed_cutoff_bound hβ
  obtain ⟨c,hc,hLower⟩ := appendix_smoothed_cutoff_uniform_lower hβ
  let C := max A B
  have hC : 0<C := hA.trans_le (le_max_left _ _)
  refine ⟨C/c,div_pos hC hc,?_⟩
  intro n i
  let N := (n:ℝ)+1
  let κ := (appendixPairEdgeIndex i:ℝ)
  let x := (shiftedNodes hβ n).value i
  let θ := (shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i
  let G := appendixSmoothedCutoffProduct hβ n x
  let R := log (2+κ)/κ^2
  let T := (1+log N)/N^2
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hκ : 0≤κ := by dsimp only [κ]; positivity
  have hR : 0≤R := div_nonneg (log_nonneg (by linarith only [hκ])) (sq_nonneg _)
  have hT : 0≤T := div_nonneg (add_nonneg zero_le_one (log_nonneg hN₁)) (sq_nonneg _)
  have hx : x≤1 := (shiftedNode_lt_one hβ i).le
  have hLow : c≤G := hLower n x hx
  have hGP : 0<G := hc.trans_le hLow
  have hGdiff : |G-1|≤B*T := by
    have H := hG n x hx
    refine ((le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans H)).trans_eq ?_
    dsimp only [T]
    ring
  have hθdiff : |θ-1|≤A*R := (hTheta n i).trans_eq (by dsimp only [R]; ring)
  have hVal : |θ-G|≤C*(R+T) := by
    rw [show θ-G=(θ-1)-(G-1) by ring]
    exact ((abs_sub _ _).trans (add_le_add
      (hθdiff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR))
      (hGdiff.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hT)))).trans_eq (by ring)
  change |θ/G-1|≤(C/c)*(R+T)
  rw [show θ/G-1=(θ-G)/G by rw [sub_div,div_self hGP.ne'],abs_div,abs_of_pos hGP]
  calc
    _ ≤ (C*(R+T))/G := div_le_div_of_nonneg_right hVal hGP.le
    _ ≤ (C*(R+T))/c := div_le_div_of_nonneg_left (by positivity) hc hLow
    _ = _ := by ring

end
end PersymmetricExtremals
