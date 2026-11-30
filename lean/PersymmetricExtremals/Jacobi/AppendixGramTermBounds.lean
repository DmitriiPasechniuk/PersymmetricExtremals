import PersymmetricExtremals.Jacobi.AppendixOrthogonalizationData

namespace PersymmetricExtremals

open Polynomial Real Set Matrix PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The reweighting term in the Gram entry. -/
def appendixGramReweightTerm {β : ℝ} (hβ : -1<β) {n : ℕ} (i j k : Fin (n+1)) : ℝ :=
  let S := articleNodes β hβ (n+1)
  let S₀ := shiftedNodes hβ n
  let p := shiftedModelPolynomial hβ n
  let θ := S₀.gapRatio S k
  appendixPolynomialWeight hβ k*(θ-1)*(p i).eval (S.value k)*(p j).eval (S.value k)

/-- The node-displacement term in the Gram entry. -/
def appendixGramDisplacementTerm {β : ℝ} (hβ : -1<β) {n : ℕ} (i j k : Fin (n+1)) : ℝ :=
  let S := articleNodes β hβ (n+1)
  let S₀ := shiftedNodes hβ n
  let p := shiftedModelPolynomial hβ n
  appendixPolynomialWeight hβ k*((p i).eval (S.value k)*(p j).eval (S.value k)-
    (p i).eval (S₀.value k)*(p j).eval (S₀.value k))

theorem appendix_gram_entry_term_split {β : ℝ} (hβ : -1<β) {n : ℕ} (i j : Fin (n+1)) :
    appendixGramError hβ i j=
      ∑ k : Fin (n+1), (appendixGramReweightTerm hβ i j k+appendixGramDisplacementTerm hβ i j k) := by
  unfold appendixGramError
  rw [←appendix_model_orthonormality hβ i j,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [appendixGramDisplacementTerm,appendixGramReweightTerm]
  ring

private theorem sampling_log_over_square_compare {u v : ℝ} (hu : 0<u) (huv : u≤v) :
    log (2+v)/v^2≤(1+1/log 2)*(log (2+u)/u^2) := by
  let K := 1+1/log 2
  have hv : 0<v := hu.trans_le huv
  have hLog₂ : 0<log 2 := log_pos (by norm_num)
  have hLu : log 2≤log (2+u) := log_le_log (by norm_num) (by linarith only [hu])
  have hLu' : 0<log (2+u) := hLog₂.trans_le hLu
  have hK : 0<K := by dsimp only [K]; positivity
  have hRatio : 1≤v/u := (le_div_iff₀ hu).mpr (by simpa only [one_mul] using huv)
  have hvu : 0<v/u := div_pos hv hu
  have hLine : 2+v≤(v/u)*(2+u) := by
    have H := mul_le_mul_of_nonneg_right hRatio (by norm_num : (0:ℝ)≤2)
    have hEq : (v/u)*(2+u)=2*(v/u)+v := by field_simp [hu.ne']
    rw [hEq]
    linarith only [H]
  have hLog : log (2+v)≤log (v/u)+log (2+u) := by
    rw [← log_mul hvu.ne' (by linarith only [hu] : 2+u≠0)]
    exact log_le_log (by linarith only [hv]) hLine
  have hMultiply : log (2+v)≤K*(v/u)*log (2+u) := by
    have hR := log_le_sub_one_of_pos hvu
    have hS := le_mul_of_one_le_left hLu'.le hRatio
    have hT : 1≤log (2+u)/log 2 := (le_div_iff₀ hLog₂).mpr (by simpa only [one_mul] using hLu)
    have hU := mul_le_mul_of_nonneg_left hT hvu.le
    calc
      _ ≤ log (v/u)+log (2+u) := hLog
      _ ≤ v/u+(v/u)*log (2+u) := add_le_add (hR.trans (sub_le_self _ zero_le_one)) hS
      _ ≤ (v/u)*(log (2+u)/log 2)+(v/u)*log (2+u) := add_le_add
        (by simpa only [mul_one] using hU) le_rfl
      _ = _ := by dsimp only [K]; ring
  have hCancel : K*(v/u)*log (2+u)/v^2=(K*log (2+u))/(u*v) := by
    field_simp [hu.ne',hv.ne']
  calc
    _ ≤ (K*(v/u)*log (2+u))/v^2 := div_le_div_of_nonneg_right hMultiply (sq_nonneg _)
    _ = _ := hCancel
    _ ≤ (K*log (2+u))/(u*u) := div_le_div_of_nonneg_left (mul_nonneg hK.le hLu'.le)
      (mul_pos hu hu) (mul_le_mul_of_nonneg_left huv hu.le)
    _ = _ := by rw [pow_two,mul_div_assoc]

private theorem sampling_abs_product_difference {a b c d : ℝ} : |a*b-c*d|≤|a-c| * |b|+|c| * |b-d| := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul])

/-- The two pointwise bounds summed in the proof of A.12. -/
theorem appendix_gram_split_bounds {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i j : Fin (n+1),
      (i.val:ℝ)≤((n:ℝ)+1)/2+1 → (j.val:ℝ)≤((n:ℝ)+1)/2+1 →
      ∀ k : Fin (n+1),
        let N := (n:ℝ)+1
        let κ := (appendixPairEdgeIndex k:ℝ)
        |appendixGramReweightTerm hβ i j k|≤C*log (2+κ)/(N*κ^2) ∧
        |appendixGramDisplacementTerm hβ i j k|≤C*(N/κ)*(1/(N^2*κ)) := by
  obtain ⟨A,hA,hValues⟩ := appendix_polynomial_segment_bounds hβ
  obtain ⟨B,hB,hDiff⟩ := appendix_model_segment_difference hβ
  obtain ⟨D,hD,hWeight⟩ := appendix_gap_ratio_sub_one_far hβ
  let K := 1+1/log 2
  have hL : 0<log 2 := log_pos (by norm_num)
  have hK : 0<K := by dsimp only [K]; positivity
  let C := max (D*K*A^2) (2*A*B)
  have hC : 0<C := (by positivity : 0<D*K*A^2).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro n i j hi hj k
  let N := (n:ℝ)+1
  let κ := (appendixPairEdgeIndex k:ℝ)
  let u := (appendixFarIndex k:ℝ)
  let S := articleNodes β hβ (n+1)
  let S₀ := shiftedNodes hβ n
  let w := appendixPolynomialWeight hβ k
  let θ := S₀.gapRatio S k
  let r := sqrt (N*w)
  let x := S₀.value k
  let y := S.value k
  let p := shiftedModelPolynomial hβ n
  let P (j : Fin (n+1)) (t : ℝ) := r*(p j).eval t
  have hN : 0<N := by dsimp only [N]; positivity
  have hκ : 0<κ := by dsimp only [κ]; exact_mod_cast appendixPairEdgeIndex_pos k
  have hκu : κ≤u := by dsimp only [κ,u]; exact_mod_cast min_le_right (k.val+1) (appendixFarIndex k)
  have hu : 0<u := hκ.trans_le hκu
  have hw : 0<w := (Finite.spectralWeights _ (betaModelFiber hβ n)).property.1 k
  have hR : r^2=N*w := sq_sqrt (mul_nonneg hN.le hw.le)
  have hBound (j : Fin (n+1)) (hj : (j.val:ℝ)≤N/2+1) (t : ℝ) (ht : t∈uIcc x y) : |P j t|≤A := by
    rw [show P j t=r*(p j).eval t from rfl,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (hValues n j hj k t ht).1
  have hI := hBound i hi y right_mem_uIcc
  have hJ := hBound j hj y right_mem_uIcc
  have hI' := hBound i hi x left_mem_uIcc
  have hD' (j : Fin (n+1)) (hj : (j.val:ℝ)≤N/2+1) : |P j y-P j x|≤B/κ^2 := by
    calc
      _ ≤ B/(κ*u) := hDiff n j hj k
      _ ≤ B/(κ*κ) := div_le_div_of_nonneg_left hB.le (mul_pos hκ hκ)
        (mul_le_mul_of_nonneg_left hκu hκ.le)
      _ = _ := by rw [pow_two]
  have hReweight : |θ-1|≤(D*K)*(log (2+κ)/κ^2) := by
    have H : |θ-1|≤D*(log (2+u)/u^2) := (hWeight n k).trans_eq (by ring)
    exact (H.trans (mul_le_mul_of_nonneg_left (sampling_log_over_square_compare hκ hκu) hD.le)).trans_eq (by ring)
  have hc : 0<log (2+κ) := log_pos (by linarith only [hκ])
  have hW : |(θ-1)*P i y*P j y|≤(D*K*A^2)*(log (2+κ)/κ^2) := by
    rw [abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul hReweight hI (abs_nonneg _) (by positivity)) hJ
      (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hM : |P i y*P j y-P i x*P j x|≤(2*A*B)/κ^2 := by
    refine sampling_abs_product_difference.trans ?_
    exact (add_le_add
      (mul_le_mul (hD' i hi) hJ (abs_nonneg _) (by positivity))
      (mul_le_mul hI' (hD' j hj) (abs_nonneg _) hA.le)).trans_eq (by ring)
  have hEq₀ : N*appendixGramReweightTerm hβ i j k=(θ-1)*P i y*P j y := by
    dsimp only [appendixGramReweightTerm,S,S₀,θ,P,y,w,p]
    linear_combination (-(θ-1)*(p i).eval y*(p j).eval y)*hR
  have hEq₁ : N*appendixGramDisplacementTerm hβ i j k=P i y*P j y-P i x*P j x := by
    dsimp only [appendixGramDisplacementTerm,S,S₀,P,x,y,w,p]
    linear_combination (-((p i).eval y*(p j).eval y-(p i).eval x*(p j).eval x))*hR
  rw [←hEq₀,abs_mul,abs_of_pos hN,mul_comm N] at hW
  rw [←hEq₁,abs_mul,abs_of_pos hN,mul_comm N] at hM
  change |appendixGramReweightTerm hβ i j k|≤C*log (2+κ)/(N*κ^2) ∧
    |appendixGramDisplacementTerm hβ i j k|≤C*(N/κ)*(1/(N^2*κ))
  constructor
  · refine ((le_div_iff₀ hN).mpr hW).trans ?_
    have hCL : D*K*A^2≤C := le_max_left _ _
    have h := mul_le_mul_of_nonneg_right hCL
      (show 0≤log (2+κ)/κ^2 by positivity)
    exact (div_le_div_of_nonneg_right h hN.le).trans_eq (by field_simp [hN.ne',hκ.ne'])
  · refine ((le_div_iff₀ hN).mpr hM).trans ?_
    have hCR : 2*A*B≤C := le_max_right _ _
    have h := div_le_div_of_nonneg_right hCR (sq_nonneg κ)
    exact (div_le_div_of_nonneg_right h hN.le).trans_eq (by field_simp [hN.ne',hκ.ne'])

/-- Squared Euclidean operator bound on the inverse of the Gram block. -/
theorem appendix_gram_inverse_square_bound {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1))
    {d : ℝ} (hd : 0<d)
    (hLower : ∀ x : Fin i.val → ℝ,
      d*(∑ j, (x j)^2)≤x ⬝ᵥ (appendixGramBlock hβ i *ᵥ x)) (x : Fin i.val → ℝ) :
    (∑ j, ((appendixGramBlock hβ i)⁻¹ *ᵥ x) j ^ (2:ℕ))≤(1/d)^2*(∑ j, (x j)^2) := by
  let M := appendixGramBlock hβ i
  let y := M⁻¹ *ᵥ x
  let Q := ∑ j, (y j)^2
  let R := ∑ j, (x j)^2
  have hQ : 0≤Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR : 0≤R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (appendix_gram_block_posDef hβ i).isUnit
  have hEq : M *ᵥ y=x := by
    change M *ᵥ (M⁻¹ *ᵥ x)=x
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M hM,Matrix.one_mulVec]
  have h := hLower y
  change d*Q≤y ⬝ᵥ (M *ᵥ y) at h
  rw [hEq] at h
  have hCS : (y ⬝ᵥ x)^2≤Q*R := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y x
  have hBound := (pow_le_pow_left₀ (mul_nonneg hd.le hQ) h 2).trans hCS
  change Q≤(1/d)^2*R
  by_cases hQ₀ : Q=0
  · rw [hQ₀]
    positivity
  have hQ' : 0<Q := lt_of_le_of_ne hQ (Ne.symm hQ₀)
  rw [mul_pow] at hBound
  have H : d^2*Q≤R := (mul_le_mul_iff_right₀ hQ').mp
    ((show Q*(d^2*Q)=d^2*Q^2 by ring).le.trans hBound)
  exact ((le_div_iff₀ (sq_pos_of_pos hd)).mpr ((mul_comm _ _).le.trans H)).trans_eq (by
    simp only [div_eq_mul_inv]
    ring)

/-- Both Euclidean row bounds in the orthogonalization argument. -/
theorem appendix_gram_row_squared_bound {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1), (i.val:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      (∑ j : Fin i.val, (appendixGramRow hβ i j)^2)≤(i.val:ℝ)*(C/N)^2 ∧
        (∑ j : Fin i.val, (appendixGramRow hβ i j)^2)≤C^2/N := by
  obtain ⟨C,hC,hEntry⟩ := appendix_gram_entry_bound hβ
  refine ⟨C,hC,?_⟩
  intro n i hi
  let N := (n:ℝ)+1
  have hN : 0<N := by dsimp only [N]; positivity
  have hI : (i.val:ℝ)≤N := by
    have h : (i.val:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast i.isLt.le
    simpa only [N,Nat.cast_succ] using h
  have hRow (j : Fin i.val) : |appendixGramRow hβ i j|≤C/N := by
    have h : ((appendixEarlierDegree i j).val:ℝ)≤(i.val:ℝ) := by exact_mod_cast j.isLt.le
    exact hEntry n i (appendixEarlierDegree i j) hi (h.trans hi)
  have hS : (∑ j : Fin i.val, (appendixGramRow hβ i j)^2)≤(i.val:ℝ)*(C/N)^2 := by
    calc
      _ ≤ ∑ _j : Fin i.val, (C/N)^2 := Finset.sum_le_sum (fun j _ => by
        have H := pow_le_pow_left₀ (abs_nonneg _) (hRow j) 2
        rwa [sq_abs] at H)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine ⟨hS,hS.trans ?_⟩
  have hEq : N*(C/N)^2=C^2/N := by field_simp [hN.ne']
  exact (mul_le_mul_of_nonneg_right hI (sq_nonneg _)).trans_eq hEq

/-- The two norm intermediates in the printed Schur complement calculation. -/
theorem appendix_gram_schur_intermediate {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1))
    {d : ℝ} (hd : 0<d)
    (hLower : ∀ x : Fin i.val → ℝ,
      d*(∑ j, (x j)^2)≤x ⬝ᵥ (appendixGramBlock hβ i *ᵥ x)) :
    let Q := ∑ j : Fin i.val, (appendixGramRow hβ i j)^2
    (∑ j : Fin i.val, |appendixProjectionRow hβ i j|)^2≤(i.val:ℝ)*d⁻¹^2*Q ∧
      |appendixGramSigma hβ i-1|≤|appendixGramError hβ i i|+d⁻¹*Q := by
  intro Q
  let M := appendixGramBlock hβ i
  let q := appendixGramRow hβ i
  let p := appendixProjectionRow hβ i
  let P := ∑ j, (p j)^2
  let S := ∑ j, |p j|
  let U := p ⬝ᵥ q
  have hP : 0≤P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ : 0≤Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hDet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (appendix_gram_block_posDef hβ i).isUnit
  have hEq : p ᵥ* M=q := by
    change (q ᵥ* M⁻¹) ᵥ* M=q
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ hDet,Matrix.vecMul_one]
  have hEnergy : d*P≤U := by
    have h := hLower p
    change d*P≤p ⬝ᵥ (M *ᵥ p) at h
    rw [Matrix.dotProduct_mulVec,hEq,dotProduct_comm] at h
    exact h
  have hU : 0≤U := (mul_nonneg hd.le hP).trans hEnergy
  have hCS : U^2≤P*Q := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
  have hUSq : d*U^2≤Q*U := by
    have H : d*U^2≤Q*(d*P) := (mul_le_mul_of_nonneg_left hCS hd.le).trans_eq (by ring)
    exact H.trans (mul_le_mul_of_nonneg_left hEnergy hQ)
  have hUQ : U≤d⁻¹*Q := by
    by_cases hZero : U=0
    · rw [hZero]
      exact mul_nonneg (inv_nonneg.mpr hd.le) hQ
    have hU₀ : 0<U := lt_of_le_of_ne hU (Ne.symm hZero)
    have H : d*U≤Q := (mul_le_mul_iff_right₀ hU₀).mp (by
      exact (show U*(d*U)=d*U^2 by ring).le.trans (hUSq.trans_eq (mul_comm _ _)))
    rw [←div_eq_inv_mul]
    exact (le_div_iff₀ hd).mpr ((mul_comm _ _).le.trans H)
  have hPP : P≤d⁻¹^2*Q := by
    calc
      _ ≤ (d⁻¹*Q)/d := (le_div_iff₀ hd).mpr ((mul_comm _ _).le.trans (hEnergy.trans hUQ))
      _ = _ := by simp only [div_eq_mul_inv]; ring
  have hS : S^2≤(i.val:ℝ)*P := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin i.val => (1:ℝ)) (fun j => |p j|)
    simpa only [one_mul,one_pow,sq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,S,P] using H
  refine ⟨(hS.trans (mul_le_mul_of_nonneg_left hPP (Nat.cast_nonneg _))).trans_eq (by ring),?_⟩
  change |(1+appendixGramError hβ i i-U)-1|≤|appendixGramError hβ i i|+d⁻¹*Q
  rw [show (1+appendixGramError hβ i i-U)-1=appendixGramError hβ i i-U by ring]
  exact (abs_sub _ _).trans (add_le_add le_rfl (by rwa [abs_of_nonneg hU]))

end
end PersymmetricExtremals
