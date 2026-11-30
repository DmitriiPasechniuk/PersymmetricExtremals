import PersymmetricExtremals.Jacobi.AppendixCouplingMonicComparison

namespace PersymmetricExtremals

open Real Polynomial Set PersymmetricExtremals.Finite Operators Chains PersymmetricExtremals.Finite.CosineModel
noncomputable section

private theorem relative_of_two_sided {A B e : ℝ} (hA : 0<A) (hB : 0<B) (he : 0≤e)
    (hUp : B≤A*(1+e)) (hLo : A≤B*(1+e)) : |B/A-1|≤e ∧ (B/A)⁻¹≤1+e := by
  have hU := (div_le_iff₀ hA).mpr (hUp.trans_eq (mul_comm _ _))
  have hL : 1≤(B/A)*(1+e) := by
    have H : 1≤B*(1+e)/A := (le_div_iff₀ hA).mpr (by simpa only [one_mul] using hLo)
    exact H.trans_eq (by ring)
  have hE : 0<1+e := by positivity
  have hDiff : 1-e≤B/A := by
    apply (le_of_mul_le_mul_right _ hE)
    exact (show (1-e)*(1+e)≤1 by nlinarith only [sq_nonneg e]).trans hL
  have hInv : (B/A)⁻¹≤1+e := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ (div_pos hB hA)).mpr (hL.trans_eq (mul_comm _ _))
  exact ⟨abs_le.mpr ⟨by linarith only [hDiff],by linarith only [hU]⟩,hInv⟩

private theorem monic_minimum_succ {n : ℕ} (M : DiscreteMeasure (n+1)) (m : ℕ) :
    appendixMonicMinimum M (m+1)=appendixMonicMinimum M m*(recurrenceLink M.reconstructed (m+1))^2 := by
  unfold appendixMonicMinimum
  rw [JacobiData.linkProduct_succ,recurrenceLink_succ,mul_pow]

private theorem recurrenceLink_of_reverse {n : ℕ} (J : Jacobi (n+1))
    (hJ : J.matrix.submatrix Fin.rev Fin.rev=J.matrix) {m : ℕ} (hm : 0<m) (hmN : m≤n) :
    recurrenceLink J (n+1-m)=recurrenceLink J m := by
  let i : Fin (n+1) := ⟨m-1,by omega⟩
  let j : Fin (n+1) := ⟨m,by omega⟩
  have h₁ : i.val+1=j.val := by dsimp only [i,j]; omega
  have h₂ : j.rev.val+1=i.rev.val := by simp only [Fin.val_rev,i,j]; omega
  have h₃ : i.rev.val=n+1-m := by simp only [Fin.val_rev,i]; omega
  have hne : i≠j := by
    intro H
    rw [H] at h₁
    omega
  have hne' : i.rev≠j.rev := fun h => hne (Fin.rev_injective h)
  have H := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => A i j) hJ
  change J.matrix i.rev j.rev=J.matrix i j at H
  simp only [Jacobi.matrix,JacobiData.matrix_apply,Nat.zero_add,hne,hne',ite_false,h₁,h₂,ite_true,
    show i.rev.val+1≠j.rev.val by omega] at H
  rw [h₃] at H
  unfold recurrenceLink
  exact (ite_eq_right (by omega : n+1-m≠0)).trans (H.trans (ite_eq_right hm.ne').symm)

/-- The printed monic ratio and its conversion to the neighboring couplings. -/
theorem appendix_coupling_ratios {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ,
      let N := (n:ℝ)+1
      let M₀ := shiftedModelMeasure hβ n
      let M := appendixTargetMeasure hβ n
      let Z₀ := appendixMonicMinimum M₀
      let Z := appendixMonicMinimum M
      let a₀ := recurrenceLink M₀.reconstructed
      let a := recurrenceLink M.reconstructed
      let c := (appendixRawMass hβ n)⁻¹
      (∀ m≤(n+1)/2, |Z m/(c*Z₀ m)-1|≤C/N) ∧
      ∀ m : ℕ, 0<m → m≤n →
        (a m/a₀ m)^2=(Z m*Z₀ (m-1))/(Z₀ m*Z (m-1)) ∧
        |(a m/a₀ m)^2-1|≤C/N ∧ |a m/a₀ m-1|≤C/N ∧
        a (n+1-m)=a m ∧ a₀ (n+1-m)=a₀ m := by
  obtain ⟨D,hD,hD'⟩ := appendix_coupling_monic_comparison hβ
  let C := 2*D*(1+D)
  have hC : 0<C := by dsimp only [C]; positivity
  have hDC : D≤C := by dsimp only [C]; nlinarith only [hD,sq_nonneg D]
  refine ⟨C,hC,?_⟩
  intro n
  let N := (n:ℝ)+1
  let M₀ := shiftedModelMeasure hβ n
  let M := appendixTargetMeasure hβ n
  let Z₀ := appendixMonicMinimum M₀
  let Z := appendixMonicMinimum M
  let a₀ := recurrenceLink M₀.reconstructed
  let a := recurrenceLink M.reconstructed
  let c := (appendixRawMass hβ n)⁻¹
  let r (m : ℕ) := Z m/(c*Z₀ m)
  have hN : 0<N := by dsimp only [N]; positivity
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hc : 0<c := inv_pos_of_pos (appendix_raw_mass_pos hβ n)
  have hZ₀ (m : ℕ) (hm : m<n+1) : 0<Z₀ m :=
    sq_pos_of_pos (linkProduct_pos M₀.reconstructed_irreducible hm)
  have hZ (m : ℕ) (hm : m<n+1) : 0<Z m :=
    sq_pos_of_pos (linkProduct_pos M.reconstructed_irreducible hm)
  have hR (m : ℕ) (hmN : m<n+1) (hm : m≤(n+1)/2) :
      |r m-1|≤D/N ∧ (r m)⁻¹≤1+D/N := by
    have H := (hD' n ⟨m,hmN⟩ (hm.trans (Nat.le_succ _))).2.2.2.2.2.2.2
    exact relative_of_two_sided (mul_pos hc (hZ₀ m hmN)) (hZ m hmN) (by positivity) H.1 H.2
  have hM₀ : M₀.reconstructed.matrix.submatrix Fin.rev Fin.rev=M₀.reconstructed.matrix := by
    have H : M₀.reconstructed=shiftedModel hβ n :=
      congrArg Subtype.val (reconstruct_spectralWeights (shiftedNodes hβ n) (shiftedModelFiber hβ n))
    rw [H]
    exact shiftedModel_persymmetric hβ
  have hM : M.reconstructed.matrix.submatrix Fin.rev Fin.rev=M.reconstructed.matrix :=
    persymmetricFiber_symmetric (articleNodes β hβ (n+1))
  have hA (m : ℕ) (hm : 0<m) (hmN : m≤n) : 0<a m := by
    have h := recurrenceLink_pos M.reconstructed_irreducible (show m-1<n by omega)
    simpa only [Nat.sub_add_cancel (Nat.succ_le_of_lt hm)] using h
  have hA₀ (m : ℕ) (hm : 0<m) (hmN : m≤n) : 0<a₀ m := by
    have h := recurrenceLink_pos M₀.reconstructed_irreducible (show m-1<n by omega)
    simpa only [Nat.sub_add_cancel (Nat.succ_le_of_lt hm)] using h
  have hRec (m : ℕ) (hm : 0<m) :
      Z m=Z (m-1)*(a m)^2 ∧ Z₀ m=Z₀ (m-1)*(a₀ m)^2 := by
    have H : m-1+1=m := Nat.sub_add_cancel (Nat.succ_le_of_lt hm)
    exact ⟨by simpa only [H] using monic_minimum_succ M (m-1),
      by simpa only [H] using monic_minimum_succ M₀ (m-1)⟩
  have hExact (m : ℕ) (hm : 0<m) (hmN : m≤n) :
      (a m/a₀ m)^2=(Z m*Z₀ (m-1))/(Z₀ m*Z (m-1)) := by
    obtain ⟨h₁,h₂⟩ := hRec m hm
    rw [h₁,h₂]
    have hZm : 0<Z (m-1) := hZ (m-1) (by omega)
    have hZ₀m : 0<Z₀ (m-1) := hZ₀ (m-1) (by omega)
    field_simp [(hA₀ m hm hmN).ne',hZm.ne',hZ₀m.ne']
  have hNear (m : ℕ) (hm : 0<m) (hmN : m≤n) (hmH : m≤(n+1)/2) :
      |(a m/a₀ m)^2-1|≤C/N := by
    have hN' : m<n+1 := Nat.lt_succ_of_le hmN
    have hNm : m-1<n+1 := by omega
    have hRm := hR m hN' hmH
    have hRm' := hR (m-1) hNm ((Nat.sub_le ..).trans hmH)
    have hID : (a m/a₀ m)^2=r m/r (m-1) := by
      rw [hExact m hm hmN]
      dsimp only [r]
      field_simp [hc.ne',(hZ₀ m hN').ne',(hZ₀ (m-1) hNm).ne',(hZ (m-1) hNm).ne']
    have hI : 0<r (m-1) := div_pos (hZ (m-1) hNm) (mul_pos hc (hZ₀ (m-1) hNm))
    have hΔ : |r m-r (m-1)|≤(2*D)/N := by
      rw [show r m-r (m-1)=(r m-1)-(r (m-1)-1) by ring]
      exact ((abs_sub _ _).trans (add_le_add hRm.1 hRm'.1)).trans_eq (by ring)
    rw [hID,show r m/r (m-1)-1=(r m-r (m-1))*(r (m-1))⁻¹ by field_simp [hI.ne'],
      abs_mul,abs_of_pos (inv_pos_of_pos hI)]
    have hB : (r (m-1))⁻¹≤1+D := hRm'.2.trans
      (add_le_add le_rfl (div_le_self hD.le hN₁))
    exact (mul_le_mul hΔ hB (inv_pos_of_pos hI).le (by positivity)).trans_eq
      (by dsimp only [C]; ring)
  refine ⟨?_,?_⟩
  · intro m hm
    have hmN : m<n+1 := by omega
    exact (hR m hmN hm).1.trans (div_le_div_of_nonneg_right hDC hN.le)
  · intro m hm hmN
    have hMir : a (n+1-m)=a m := recurrenceLink_of_reverse M.reconstructed hM hm hmN
    have hMir₀ : a₀ (n+1-m)=a₀ m := recurrenceLink_of_reverse M₀.reconstructed hM₀ hm hmN
    have hBound : |(a m/a₀ m)^2-1|≤C/N := by
      by_cases h : m≤(n+1)/2
      · exact hNear m hm hmN h
      · rw [←hMir,←hMir₀]
        exact hNear (n+1-m) (by omega) (by omega) (by omega)
    have hP : 0<a m/a₀ m := div_pos (hA m hm hmN) (hA₀ m hm hmN)
    have hRoot : |a m/a₀ m-1|≤|(a m/a₀ m)^2-1| := by
      rw [show (a m/a₀ m)^2-1=(a m/a₀ m-1)*(a m/a₀ m+1) by ring,abs_mul,
        abs_of_pos (add_pos hP zero_lt_one)]
      exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left hP.le)
    exact ⟨hExact m hm hmN,hBound,hRoot.trans hBound,hMir,hMir₀⟩

end
end PersymmetricExtremals
