import PersymmetricExtremals.Jacobi.AppendixCutoffFactorSplitting
import PersymmetricExtremals.Jacobi.AppendixNodeWeightSums

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The inner and residual outer logarithms are summed separately at the printed scales. -/
theorem appendix_cutoff_factor_log_sums {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∃ n₀ : ℕ, ∀ n≥n₀, ∀ i : Fin (n+1),
      1/2≤(shiftedNodes hβ n).value i →
      let N := (n:ℝ)+1
      let z₀ := (shiftedNodes hβ n).value
      let z := (articleNodes β hβ (n+1)).value
      (∑ j ∈ appendixCutoffInner hβ i, |log (|z₀ i-z₀ j|/|z i-z j|)|)≤C*(1+log N)/N^3 ∧
      (∑ j ∈ appendixCutoffOuter hβ n, |log ((z₀ i-z j)/(z i-z j))|)≤C/N^3 := by
  obtain ⟨A,hA,m,hInner⟩ := appendix_cutoff_inner_log_bound hβ
  obtain ⟨k,hOuter⟩ := appendix_cutoff_outer_residual_bound hβ
  obtain ⟨B,hB,hFine⟩ := appendix_fine_node_error hβ
  let C := max (2*A) (10*B)
  have hC : 0<C := (by positivity : 0<2*A).trans_le (le_max_left _ _)
  refine ⟨C,hC,max m k,?_⟩
  intro n hn i hi
  let N := (n:ℝ)+1
  let z₀ := (shiftedNodes hβ n).value
  let z := (articleNodes β hβ (n+1)).value
  let I := appendixCutoffInner hβ i
  let J := appendixCutoffOuter hβ n
  let f (j : Fin (n+1)) := |log (|z₀ i-z₀ j|/|z i-z j|)|
  let g (j : Fin (n+1)) := |log ((z₀ i-z j)/(z i-z j))|
  let d (j : Fin (n+1)) := |(j.val:ℝ)-(i.val:ℝ)|
  have hN : 0<N := by dsimp only [N]; positivity
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hNL : 0≤1+log N := add_nonneg zero_le_one (log_nonneg hN₁)
  have hA' : 0≤A/N^3 := by positivity
  have hi' : (1/4:ℝ)≤z₀ i := (by norm_num : (1/4:ℝ)≤1/2).trans hi
  have hI (j : Fin (n+1)) (hj : j∈I) : f j≤(A/N^3)*(d j)⁻¹ := by
    obtain ⟨hij,hj'⟩ := Finset.mem_filter.mp hj
    exact ((hInner n ((le_max_left _ _).trans hn) i j (Finset.mem_erase.mp hij).1.symm hi' hj').2
      ).trans_eq (by rw [div_mul_eq_div_div,div_eq_mul_inv (A/N^3)])
  have hH : Finite.indexHarmonic (n+1)≤1+log N := by
    simpa only [Finite.indexHarmonic,Nat.cast_succ] using harmonic_le_one_add_log (n+1)
  change (∑ j ∈ I, f j)≤C*(1+log N)/N^3 ∧ (∑ j ∈ J, g j)≤C/N^3
  constructor
  · calc
      _ ≤ ∑ j ∈ I, (A/N^3)*(d j)⁻¹ := Finset.sum_le_sum hI
      _ = (A/N^3)*(∑ j ∈ I, (d j)⁻¹) := (Finset.mul_sum _ _ _).symm
      _ ≤ (A/N^3)*(∑ j ∈ Finset.univ.erase i, (d j)⁻¹) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ => inv_nonneg.mpr (abs_nonneg _))) hA'
      _ ≤ (A/N^3)*(2*Finite.indexHarmonic (n+1)) :=
        mul_le_mul_of_nonneg_left (appendix_gap_sum i) hA'
      _ ≤ (A/N^3)*(2*(1+log N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH (by norm_num)) hA'
      _ = 2*A*(1+log N)/N^3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hNL) (by positivity)
  · have hNI : (i.val:ℝ)+1≤N := by
      dsimp only [N]
      gcongr
      exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hB' : |appendixNodeDisplacement hβ i|≤B/N^4 := (hFine n i hi').trans (by
      calc
        _ ≤ B*N/N^5 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNI hB.le) (by positivity)
        _ = _ := by field_simp [hN.ne'])
    have hJ (j : Fin (n+1)) (hj : j∈J) : g j≤10*B/N^4 :=
      ((hOuter n ((le_max_right _ _).trans hn) i hi j hj).trans
        (mul_le_mul_of_nonneg_left hB' (by norm_num))).trans_eq (by ring)
    have hCard : (J.card:ℝ)≤N := by
      have H := Finset.card_le_univ J
      rw [Fintype.card_fin] at H
      simpa only [N,Nat.cast_succ] using (show (J.card:ℝ)≤(↑(n+1):ℝ) by exact_mod_cast H)
    calc
      _ ≤ ∑ _j ∈ J, 10*B/N^4 := Finset.sum_le_sum hJ
      _ = (J.card:ℝ)*(10*B/N^4) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ N*(10*B/N^4) := mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = 10*B/N^3 := by field_simp [hN.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The central weight estimate, with a denominator that stays positive at dimension one. -/
theorem appendix_cutoff_weight_central_plus {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1), 1/2≤(shiftedNodes hβ n).value i →
      |appendixCutoffWeightFactor hβ i-1|≤C*(1+log ((n:ℝ)+1))/((n:ℝ)+1)^3 := by
  obtain ⟨A,hA,m,hFactors⟩ := appendix_cutoff_factor_log_sums hβ
  obtain ⟨c,hc,hG⟩ := appendix_smoothed_cutoff_uniform_lower hβ
  obtain ⟨D,_,hRatio⟩ := appendix_gap_ratio_uniform hβ
  let B := max 0 (log (exp D/c))
  let R (n : ℕ) := (1+log ((n:ℝ)+1))/((n:ℝ)+1)^3
  let t (n : ℕ) (i : Fin (n+1)) := appendixCutoffWeightFactor hβ i
  have hR (n : ℕ) : 0<R n := by
    dsimp only [R]
    exact div_pos (add_pos_of_pos_of_nonneg zero_lt_one
      (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))) (by positivity)
  let Q (n : ℕ) := ∑ i : Fin (n+1), |t n i-1|/R n
  let C := 2*A*exp B+(∑ j ∈ Finset.range m, Q j)
  have hQ (n : ℕ) : 0≤Q n := Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (hR n).le
  have hC : 0<C := add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun n _ => hQ n)
  refine ⟨C,hC,?_⟩
  intro n i hi
  rw [show C*(1+log ((n:ℝ)+1))/((n:ℝ)+1)^3=C*R n by dsimp only [R]; ring]
  change |t n i-1|≤C*R n
  by_cases hn : m≤n
  · let x := (shiftedNodes hβ n).value i
    let G := appendixSmoothedCutoffProduct hβ n x
    let θ := (shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i
    obtain ⟨hLo,hUp⟩ := hRatio n i
    have hLower : c≤G := hG n x (shiftedNode_lt_one hβ i).le
    have hGP : 0<G := hc.trans_le hLower
    have hPos : 0<t n i := div_pos ((exp_pos _).trans_le hLo) hGP
    have hBound : t n i≤exp D/c := by
      change θ/G≤_
      exact (div_le_div_of_nonneg_right hUp hGP.le).trans (div_le_div_of_nonneg_left (exp_pos _).le hc hLower)
    have hL : log (t n i)≤B := (log_le_log hPos hBound).trans (le_max_right _ _)
    have hE := appendix_exp_sub_one_bound (le_max_left _ _) hL
    rw [exp_log hPos] at hE
    let N := (n:ℝ)+1
    have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hN₃ : 0<N^3 := pow_pos (zero_lt_one.trans_le hN₁) _
    obtain ⟨hInner,hOuter⟩ := hFactors n hn i hi
    have hLog : |log (t n i)|≤2*A*R n := by
      change |log (appendixCutoffWeightFactor hβ i)|≤_
      rw [(appendix_cutoff_factors_exact hβ i hi).2]
      refine (abs_add_le _ _).trans ?_
      have hOuter' : A/N^3≤A*(1+log N)/N^3 := div_le_div_of_nonneg_right
        (le_mul_of_one_le_right hA.le (le_add_of_nonneg_right (log_nonneg hN₁))) hN₃.le
      exact (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans hInner)
        ((Finset.abs_sum_le_sum_abs _ _).trans (hOuter.trans hOuter'))).trans_eq (by dsimp only [R,N]; ring)
    calc
      _ ≤ exp B*|log (t n i)| := hE
      _ ≤ exp B*(2*A*R n) := mul_le_mul_of_nonneg_left hLog (exp_pos _).le
      _ = (2*A*exp B)*R n := by ring
      _ ≤ C*R n := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hQ j)) (hR n).le
  · apply (div_le_iff₀ (hR n)).mp
    calc
      _ ≤ Q n := Finset.single_le_sum (fun j _ => div_nonneg (abs_nonneg _) (hR n).le) (Finset.mem_univ i)
      _ ≤ ∑ j ∈ Finset.range m, Q j :=
        Finset.single_le_sum (fun j _ => hQ j) (Finset.mem_range.mpr (lt_of_not_ge hn))
      _ ≤ C := le_add_of_nonneg_left (by positivity)

end
end PersymmetricExtremals
