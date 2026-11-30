import PersymmetricExtremals.Jacobi.AppendixChristoffelWeightTransfer
import PersymmetricExtremals.Jacobi.AppendixModelTopDisplacement
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace PersymmetricExtremals

open Real Polynomial Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The uniform summability of the weight-factor error in A.14. -/
theorem appendix_cutoff_factor_error_sum {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, (∑ i : Fin (n+1), |appendixCutoffWeightFactor hβ i-1|)≤C := by
  obtain ⟨A,hA,hRate⟩ := appendix_cutoff_weight_bounds hβ
  obtain ⟨D,hD,hSum⟩ := appendix_weight_rate_sum
  refine ⟨A*(2*D+1),by positivity,?_⟩
  intro n
  let N := (n:ℝ)+1
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hN : 0<N := zero_lt_one.trans_le hN₁
  have hLog : log N/N≤1 := (div_le_one hN).mpr (by linarith only [log_le_sub_one_of_pos hN])
  calc
    _ ≤ ∑ i : Fin (n+1), A*(appendixWeightRate (appendixPairEdgeIndex i)+log N/N^2) :=
      Finset.sum_le_sum (fun i _ => (hRate n i).2)
    _ = A*((∑ i : Fin (n+1), appendixWeightRate (appendixPairEdgeIndex i))+log N/N) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      congr 2
      rw [Nat.cast_succ]
      change N*(log N/N^2)=log N/N
      field_simp [hN.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hSum n).2 hLog) hA.le

/-- The inverse cutoff has the same first- and second-derivative bounds as the cutoff. -/
theorem appendix_christoffel_inverse_cutoff_bounds {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ,
      let H (x : ℝ) := (appendixSmoothedCutoffProduct hβ n x)⁻¹
      let N := (n:ℝ)+1
      ContDiff ℝ 2 H ∧ ∀ x≤1,
        |H x-1|+|deriv H x|+|deriv (deriv H) x|≤C*(1+log N)/N^2 := by
  obtain ⟨A,hA,hRates⟩ := appendix_smoothed_cutoff_bound hβ
  obtain ⟨d,hd,hLower⟩ := appendix_smoothed_cutoff_uniform_lower hβ
  let C := A/d+A/d^2+(A/d^2+2*A^2/d^3)
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro n
  let G := appendixSmoothedCutoffProduct hβ n
  let H (x : ℝ) := (G x)⁻¹
  let N := (n:ℝ)+1
  let F := (1+log N)/N^2
  have hN₀ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hN : 0<N := zero_lt_one.trans_le hN₀
  have hF : 0≤F := div_nonneg (add_nonneg zero_le_one (log_nonneg hN₀)) (sq_nonneg _)
  have hF₁ : F≤1 := by
    apply (div_le_one (sq_pos_of_pos hN)).mpr
    have H := mul_nonneg (sub_nonneg.mpr hN₀) hN.le
    nlinarith only [H,log_le_sub_one_of_pos hN]
  have hPos (x : ℝ) : 0<G x := appendix_smoothed_cutoff_all_sizes_pos hβ n x
  have hCD := appendix_smoothed_cutoff_contDiff_all_sizes hβ n
  have hCD₂ : ContDiff ℝ 2 G := hCD.of_le (by simp)
  have hCD' : ContDiff ℝ 1 (deriv G) := hCD₂.deriv'
  have hGG (x : ℝ) : HasDerivAt G (deriv G x) x := (hCD₂.differentiable (by norm_num) x).hasDerivAt
  have hG' (x : ℝ) : HasDerivAt (deriv G) (deriv (deriv G) x) x :=
    (hCD'.differentiable (by norm_num) x).hasDerivAt
  have hH (x : ℝ) : HasDerivAt H (-deriv G x/(G x)^2) x := (hGG x).inv (hPos x).ne'
  have hH' (x : ℝ) : deriv H x= -deriv G x*(H x)^2 := by
    rw [(hH x).deriv]
    dsimp only [H]
    rw [div_eq_mul_inv,inv_pow]
  have hH'' (x : ℝ) : deriv (deriv H) x=2*(deriv G x)^2/(G x)^3-deriv (deriv G) x/(G x)^2 := by
    have HI := (hG' x).neg.mul ((hH x).pow 2)
    change HasDerivAt (fun y => -deriv G y*(H y)^2) _ x at HI
    have hId : deriv H=(fun y => -deriv G y*(H y)^2) := funext hH'
    rw [hId,HI.deriv]
    change -deriv (deriv G) x*(H x)^2+(-deriv G x)*
      ((↑(2:ℕ):ℝ)*(H x)^(2-1)*(-deriv G x/(G x)^2))=
        2*(deriv G x)^2/(G x)^3-deriv (deriv G) x/(G x)^2
    norm_num
    dsimp only [H]
    field_simp [(hPos x).ne']
    ring
  refine ⟨hCD₂.inv (fun x => (hPos x).ne'),?_⟩
  intro x hx
  have hdG : d≤G x := hLower n x hx
  have hAll : |G x-1|+|deriv G x|+|deriv (deriv G) x|≤A*F := (hRates n x hx).trans_eq (by dsimp only [F]; ring)
  have hV : |G x-1|≤A*F := by
    linarith only [hAll,abs_nonneg (deriv G x),abs_nonneg (deriv (deriv G) x)]
  have hD : |deriv G x|≤A*F := by
    linarith only [hAll,abs_nonneg (G x-1),abs_nonneg (deriv (deriv G) x)]
  have hDD : |deriv (deriv G) x|≤A*F := by
    linarith only [hAll,abs_nonneg (G x-1),abs_nonneg (deriv G x)]
  have hF₂ : F^2≤F := by
    have H := mul_le_of_le_one_right hF hF₁
    simpa only [pow_two] using H
  have hSq : (deriv G x)^2≤A^2*F := by
    have H := pow_le_pow_left₀ (abs_nonneg _) hD 2
    rw [sq_abs,mul_pow] at H
    exact H.trans (mul_le_mul_of_nonneg_left hF₂ (sq_nonneg _))
  have hVal : |H x-1|≤(A/d)*F := by
    have H' : H x-1= -(G x-1)/(G x) := by
      dsimp only [H]
      field_simp [(hPos x).ne']
      ring
    rw [H',abs_div,abs_neg,abs_of_pos (hPos x)]
    exact ((div_le_div_of_nonneg_right hV (hPos x).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hA.le hF) hd hdG)).trans_eq (by ring)
  have hFirst : |deriv H x|≤(A/d^2)*F := by
    rw [(hH x).deriv,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (G x))]
    exact ((div_le_div_of_nonneg_right hD (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (mul_nonneg hA.le hF) (sq_pos_of_pos hd)
        (pow_le_pow_left₀ hd.le hdG 2))).trans_eq (by ring)
  have hSecond : |deriv (deriv H) x|≤(A/d^2+2*A^2/d^3)*F := by
    rw [hH'']
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_div,abs_of_nonneg (by positivity : 0≤2*(deriv G x)^2),
      abs_of_nonneg (pow_nonneg (hPos x).le 3),abs_of_nonneg (sq_nonneg (G x))]
    have h₀ : 2*(deriv G x)^2/(G x)^3≤(2*A^2/d^3)*F :=
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by norm_num)) (pow_nonneg (hPos x).le _)).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hd _) (pow_le_pow_left₀ hd.le hdG _))).trans_eq (by ring)
    have h₁ : |deriv (deriv G) x|/(G x)^2≤(A/d^2)*F :=
      ((div_le_div_of_nonneg_right hDD (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hA.le hF) (sq_pos_of_pos hd)
          (pow_le_pow_left₀ hd.le hdG 2))).trans_eq (by ring)
    exact (add_le_add h₀ h₁).trans_eq (by ring)
  exact (add_le_add (add_le_add hVal hFirst) hSecond).trans_eq (by dsimp only [C,F]; ring)

/-- The two article node sets lie below the right endpoint of the cutoff estimates. -/
theorem appendix_christoffel_segment_nodes_le_one {β : ℝ} (hβ : -1<β)
    {n : ℕ} (i : Fin (n+1)) :
    (shiftedNodes hβ n).value i≤1 ∧ (articleNodes β hβ (n+1)).value i≤1 := by
  constructor
  · rw [appendix_shiftedNodes_value_cos hβ i]
    have H := mul_le_mul_of_nonneg_left (cos_le_one (modelAngle β i))
      (sub_nonneg.mpr (epsilon_lt_one (n := n) hβ).le)
    linarith only [H]
  · exact (Jacobi.nodes_interval (by norm_num : (-1:ℝ)< -1/2) hβ i).2.le

private theorem appendix_christoffel_node_shift_bound {β : ℝ} (hβ : -1<β)
    {A : ℝ} (_hA : 0<A) (n : ℕ) (i : Fin (n+1))
    (H : ℝ → ℝ) (hH : Differentiable ℝ H)
    (hBound : ∀ x≤1, |deriv H x|≤A*(1+log ((n:ℝ)+1))/((n:ℝ)+1)^2) :
    let z := (articleNodes β hβ (n+1)).value i
    let z₀ := (shiftedNodes hβ n).value i
    |H z-H z₀|≤(A*(1+log ((n:ℝ)+1))/((n:ℝ)+1)^2)*|z-z₀| := by
  intro z z₀
  let I := uIcc z₀ z
  obtain ⟨h₀,h₁⟩ := appendix_christoffel_segment_nodes_le_one hβ i
  have hI {x : ℝ} (hx : x∈I) : x≤1 := hx.2.trans (max_le h₀ h₁)
  have hD (x : ℝ) (_hx : x∈I) : HasDerivWithinAt H (deriv H x) I x :=
    (hH x).hasDerivAt.hasDerivWithinAt
  have hB (x : ℝ) (hx : x∈I) : ‖deriv H x‖≤A*(1+log ((n:ℝ)+1))/((n:ℝ)+1)^2 := by
    rw [Real.norm_eq_abs]
    exact hBound x (hI hx)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
    (convex_uIcc z₀ z) left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using h

/-- The two cutoff values at the top nodes agree to the printed seventh-order scale. -/
theorem appendix_christoffel_top_cutoff_ratio {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ,
      let N := (n:ℝ)+1
      let z := (articleNodes β hβ (n+1)).value 0
      let z₀ := (shiftedNodes hβ n).value 0
      let G := appendixSmoothedCutoffProduct hβ n
      |G z/G z₀-1|≤C*(1+log N)/N^7 := by
  obtain ⟨A,hA,hB⟩ := appendix_smoothed_cutoff_bound hβ
  obtain ⟨d,hd,hLower⟩ := appendix_smoothed_cutoff_uniform_lower hβ
  obtain ⟨B,_,hB₀,_,hTop⟩ := appendix_model_polynomial_top_displacement hβ
  refine ⟨A*B/d,by positivity,?_⟩
  intro n
  let N := (n:ℝ)+1
  let z := (articleNodes β hβ (n+1)).value 0
  let z₀ := (shiftedNodes hβ n).value 0
  let G := appendixSmoothedCutoffProduct hβ n
  have hN : 0<N := by dsimp only [N]; positivity
  have hDeg : ((0:Fin (n+1)).val:ℝ)≤((n:ℝ)+1)/2+1 := by
    simpa only [Fin.val_zero,Nat.cast_zero] using (show 0≤((n:ℝ)+1)/2+1 by positivity)
  have hZ : |z-z₀|≤B/N^5 := (hTop n 0 hDeg).1
  have hR (x : ℝ) (hx : x≤1) : |deriv G x|≤A*(1+log N)/N^2 := by
    have H := hB n x hx
    change |G x-1|+|deriv G x|+|deriv (deriv G) x|≤_ at H
    linarith only [H,abs_nonneg (G x-1),abs_nonneg (deriv (deriv G) x)]
  have hD : Differentiable ℝ G := (appendix_smoothed_cutoff_contDiff_all_sizes hβ n).differentiable (by simp)
  have hSeg := appendix_christoffel_node_shift_bound hβ hA n 0 G hD hR
  have hG₀ : d≤G z₀ := hLower n z₀ (appendix_christoffel_segment_nodes_le_one hβ (0:Fin (n+1))).1
  have hG : 0<G z₀ := hd.trans_le hG₀
  have hF : 0≤A*(1+log N)/N^2 := by
    exact div_nonneg (mul_nonneg hA.le (add_nonneg zero_le_one
      (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))))) (sq_nonneg _)
  change |G z/G z₀-1|≤(A*B/d)*(1+log N)/N^7
  rw [show G z/G z₀-1=(G z-G z₀)/G z₀ by field_simp [hG.ne'],abs_div,abs_of_pos hG]
  calc
    _ ≤ ((A*(1+log N)/N^2)*(B/N^5))/(G z₀) := div_le_div_of_nonneg_right
      (hSeg.trans (mul_le_mul_of_nonneg_left hZ hF)) hG.le
    _ ≤ ((A*(1+log N)/N^2)*(B/N^5))/d := div_le_div_of_nonneg_left (by positivity) hd hG₀
    _ = _ := by field_simp [hN.ne',hd.ne']

/-- The bracket in the reverse norm decomposition is controlled by the
weight-factor error and the displaced inverse cutoff. -/
theorem appendix_christoffel_inverse_cutoff_bracket {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let N := (n:ℝ)+1
      let z := (articleNodes β hβ (n+1)).value i
      let z₀ := (shiftedNodes hβ n).value i
      let G := appendixSmoothedCutoffProduct hβ n
      let t := appendixCutoffWeightFactor hβ i
      |(G z₀*t)⁻¹-(G z)⁻¹|≤C*(|t-1|+((1+log N)/N^2)*|z-z₀|) := by
  obtain ⟨A,hA,hDeriv⟩ := appendix_christoffel_inverse_cutoff_bounds hβ
  obtain ⟨D,hD,hGap⟩ := appendix_gap_ratio_uniform hβ
  let C := max (exp D) A
  have hC : 0<C := (exp_pos D).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro n i
  let N := (n:ℝ)+1
  let z := (articleNodes β hβ (n+1)).value i
  let z₀ := (shiftedNodes hβ n).value i
  let G := appendixSmoothedCutoffProduct hβ n
  let H (x : ℝ) := (G x)⁻¹
  let t := appendixCutoffWeightFactor hβ i
  let θ := (shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i
  have hG : 0<G z₀ := appendix_smoothed_cutoff_all_sizes_pos hβ n z₀
  have hEq : G z₀*t=θ := by
    change G z₀*(θ/(G z₀))=θ
    rw [mul_comm,div_mul_cancel₀ _ hG.ne']
  have hθ : 0<θ := (exp_pos (-D)).trans_le (hGap n i).1
  have hHb (x : ℝ) (hx : x≤1) : |deriv H x|≤A*(1+log N)/N^2 := by
    have H' := (hDeriv n).2 x hx
    change |H x-1|+|deriv H x|+|deriv (deriv H) x|≤_ at H'
    linarith only [H',abs_nonneg (H x-1),abs_nonneg (deriv (deriv H) x)]
  have hDiff : Differentiable ℝ H := (hDeriv n).1.differentiable (by norm_num)
  have hV := appendix_christoffel_node_shift_bound hβ hA n i H hDiff hHb
  have hDiff' : |H z₀-H z|≤A*(((1+log N)/N^2)*|z-z₀|) := by
    rw [abs_sub_comm]
    exact hV.trans_eq (by ring)
  have hTerm : |θ⁻¹-H z₀|≤exp D*|t-1| := by
    have E : θ⁻¹-H z₀= -(t-1)/θ := by
      dsimp only [H]
      rw [←hEq] at hθ ⊢
      have ht : t≠0 := by intro ht; rw [ht,mul_zero] at hθ; exact (lt_irrefl 0) hθ
      field_simp [hG.ne',ht]
      ring
    rw [E,abs_div,abs_neg,abs_of_pos hθ]
    have hInv : θ⁻¹≤exp D := ((inv_le_inv₀ hθ (exp_pos (-D))).mpr (hGap n i).1).trans_eq
      (by rw [←exp_neg,neg_neg])
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hInv (abs_nonneg _)
  have hF : 0≤((1+log N)/N^2)*|z-z₀| := by
    have h : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact mul_nonneg (div_nonneg (add_nonneg zero_le_one (log_nonneg h)) (sq_nonneg _)) (abs_nonneg _)
  change |(G z₀*t)⁻¹-H z|≤C*(|t-1|+((1+log N)/N^2)*|z-z₀|)
  rw [hEq,show θ⁻¹-H z=(θ⁻¹-H z₀)+(H z₀-H z) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hTerm hDiff')).trans
    ((add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hF)).trans_eq (by ring))

end
end PersymmetricExtremals
