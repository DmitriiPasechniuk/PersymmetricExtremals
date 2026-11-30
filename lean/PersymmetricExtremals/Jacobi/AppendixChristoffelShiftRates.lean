import PersymmetricExtremals.Jacobi.AppendixChristoffelMassRates

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The two explicit sums in the middle of (A.21). -/
def appendixChristoffelShiftTerms {β : ℝ} (hβ : -1<β) (n m : ℕ) : ℝ :=
  let N := (n:ℝ)+1
  let I := appendixChristoffelCentral hβ n
  let J := (Finset.univ : Finset (Fin (n+1))).filter fun i => i∉I
  (∑ i ∈ I, ((m:ℝ)*N/((i.val:ℝ)+1))*(((i.val:ℝ)+1)/N^5)) +
    ∑ i ∈ J, (N/((m:ℝ)*(appendixPairEdgeIndex i:ℝ)))*(1/(N^2*(appendixPairEdgeIndex i:ℝ)))

private theorem appendix_christoffel_shift_terms_bound {β : ℝ} (hβ : -1<β) :
    ∃ B>0, ∀ n m : ℕ, 0<m → m≤n+1 →
      appendixChristoffelShiftTerms hβ n m≤B/(((n:ℝ)+1)*m) := by
  obtain ⟨B,hB,hInverse⟩ := appendix_christoffel_inverse_square_sum
  refine ⟨1+B,by positivity,?_⟩
  intro n m hm hmN
  let N := (n:ℝ)+1
  let I := appendixChristoffelCentral hβ n
  let J := (Finset.univ : Finset (Fin (n+1))).filter fun i => i∉I
  have hN : 0<N := by unfold N; positivity
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hmN' : (m:ℝ)≤N := by unfold N; exact_mod_cast hmN
  have hCentral : (∑ i ∈ I, ((m:ℝ)*N/((i.val:ℝ)+1))*(((i.val:ℝ)+1)/N^5))≤1/(N*m) := by
    have hCard : (I.card:ℝ)≤N := by
      unfold N
      exact_mod_cast (I.card_le_univ.trans_eq (Fintype.card_fin (n+1)))
    calc
      _ = ∑ _ ∈ I, (m:ℝ)/N^4 := by
        apply Finset.sum_congr rfl
        intro i _
        have hi : 0<(i.val:ℝ)+1 := by positivity
        field_simp [hN.ne',hi.ne']
      _ = (I.card:ℝ)*((m:ℝ)/N^4) := by simp
      _ ≤ N*((m:ℝ)/N^4) := mul_le_mul_of_nonneg_right hCard (by positivity)
      _ ≤ 1/(N*m) := by
        have h := pow_le_pow_left₀ hmR.le hmN' 2
        apply (le_div_iff₀ (mul_pos hN hmR)).2
        calc
          _ = ((m:ℝ)^2)/N^2 := by field_simp [hN.ne']
          _ ≤ _ := (div_le_one (sq_pos_of_pos hN)).2 h
  have hFar : (∑ i ∈ J, (N/((m:ℝ)*(appendixPairEdgeIndex i:ℝ)))*
      (1/(N^2*(appendixPairEdgeIndex i:ℝ))))≤B/(N*m) := by
    have hSum : (∑ i ∈ J, 1/(appendixPairEdgeIndex i:ℝ)^2)≤B := by
      have h : (∑ i ∈ J, 1/(appendixPairEdgeIndex i:ℝ)^2)≤
          ∑ i : Fin (n+1), 1/(appendixPairEdgeIndex i:ℝ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun _ _ _ => by positivity)
      exact h.trans (hInverse n)
    calc
      _ = ∑ i ∈ J, (1/(N*m))*(1/(appendixPairEdgeIndex i:ℝ)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        have hi : 0<(appendixPairEdgeIndex i:ℝ) := by exact_mod_cast appendixPairEdgeIndex_pos i
        field_simp [hN.ne',hmR.ne',hi.ne']
      _ = (1/(N*m))*(∑ i ∈ J, 1/(appendixPairEdgeIndex i:ℝ)^2) := by rw [Finset.mul_sum]
      _ ≤ (1/(N*m))*B := mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = _ := by ring
  change _ + _ ≤ _
  exact (add_le_add hCentral hFar).trans_eq (by ring)

/-- (A.21) for either minimizer, keeping the paper's two intermediate sums. -/
theorem appendix_christoffel_squared_norm_shift {β : ℝ} (hβ : -1<β) {target : Bool}
    (hPolynomials : AppendixChristoffelPolynomialBounds hβ target) {L : ℝ} (hL : 0<L) :
    ∃ C₀>0, ∃ C>0, ∃ N₀≥(3:ℝ), ∀ n m : ℕ,
      N₀≤(n:ℝ)+1 → 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M := appendixChristoffelMeasure hβ n target
      let y := M.node 0
      let Λ := M.christoffelValue m y
      let R := M.christoffelMinimizer m y
      Λ≤L/(m:ℝ)^2 →
      (∑ i : Fin (n+1), appendixPolynomialWeight hβ i*
        |(R.eval ((articleNodes β hβ (n+1)).value i))^2-
          (R.eval ((shiftedNodes hβ n).value i))^2|)≤C₀*Λ*appendixChristoffelShiftTerms hβ n m ∧
      C₀*Λ*appendixChristoffelShiftTerms hβ n m≤C*Λ/(N*m) := by
  obtain ⟨A₀,hA₀,A,hA,N₀,hN₀,hMass⟩ := appendix_christoffel_mass_rates hβ hPolynomials hL
  obtain ⟨B,hB,hFine⟩ := appendix_fine_node_error hβ
  obtain ⟨D,hD,hGeneral⟩ := appendix_christoffel_node_error hβ
  obtain ⟨E,hE,hTerms⟩ := appendix_christoffel_shift_terms_bound hβ
  let C₀ := 2*A*max B D
  have hC₀ : 0<C₀ := by unfold C₀; exact mul_pos (by positivity) (hB.trans_le (le_max_left _ _))
  refine ⟨C₀,hC₀,C₀*E,mul_pos hC₀ hE,N₀,hN₀,?_⟩
  intro n m hN hm hmHalf N M y Λ R hΛUpper
  have hN₃ : 3≤N := hN₀.trans hN
  have hmN : m≤n+1 := by
    have h : (m:ℝ)≤(n:ℝ)+1 := by linarith only [hmHalf,hN₃]
    exact_mod_cast h
  have hΛ : 0<Λ := inv_pos_of_pos (M.christoffelKernel_pos hm y)
  let I := appendixChristoffelCentral hβ n
  let J := (Finset.univ : Finset (Fin (n+1))).filter fun i => i∉I
  let z₀ := (shiftedNodes hβ n).value
  let z := (articleNodes β hβ (n+1)).value
  let w (i : Fin (n+1)) := appendixPolynomialWeight hβ i
  let G (i : Fin (n+1)) := w i*|R.eval (z i)^2-R.eval (z₀ i)^2|
  let F (i : Fin (n+1)) := ((m:ℝ)*N/((i.val:ℝ)+1))*(((i.val:ℝ)+1)/N^5)
  let H (i : Fin (n+1)) := (N/((m:ℝ)*(appendixPairEdgeIndex i:ℝ)))*
    (1/(N^2*(appendixPairEdgeIndex i:ℝ)))
  have hRowCentral (i : Fin (n+1)) (hi : i∈I) : G i≤C₀*Λ*F i := by
    let k := (i.val:ℝ)+1
    have hLocation : (1/4:ℝ)≤z₀ i :=
      (by norm_num : (1/4:ℝ)≤1/2).trans ((appendix_mem_christoffel_central hβ).1 hi)
    have hProd : ∀ x∈uIcc (z₀ i) (z i), w i*|R.eval x*R.derivative.eval x|≤A*Λ*m*N/k := by
      intro x hx
      have h := (hMass n m hN hm hmHalf hΛUpper i x hx).2 hi
      exact h.2.1.trans h.2.2
    have hShift : |z i-z₀ i|≤max B D*k/N^5 :=
      (hFine n i hLocation).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
    calc
      G i ≤ 2*(A*Λ*m*N/k)*|z i-z₀ i| :=
        appendix_weighted_square_shift (appendix_christoffel_weight_pos hβ i).le hProd
      _ ≤ 2*(A*Λ*m*N/k)*(max B D*k/N^5) := mul_le_mul_of_nonneg_left hShift (by positivity)
      _ = _ := by unfold C₀ F; ring
  have hRowFar (i : Fin (n+1)) (hi : i∈J) : G i≤C₀*Λ*H i := by
    let κ := (appendixPairEdgeIndex i:ℝ)
    have hκ : 0<κ := by unfold κ; exact_mod_cast appendixPairEdgeIndex_pos i
    have hi' : i∉I := (Finset.mem_filter.mp hi).2
    have hProd : ∀ x∈uIcc (z₀ i) (z i), w i*|R.eval x*R.derivative.eval x|≤A*Λ*N/(m*κ) := by
      intro x hx
      have h := (hMass n m hN hm hmHalf hΛUpper i x hx).1 hi'
      exact h.2.2.1.trans h.2.2.2
    have hShift : |z i-z₀ i|≤max B D/(N^2*κ) :=
      (hGeneral n i).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    calc
      G i ≤ 2*(A*Λ*N/(m*κ))*|z i-z₀ i| :=
        appendix_weighted_square_shift (appendix_christoffel_weight_pos hβ i).le hProd
      _ ≤ 2*(A*Λ*N/(m*κ))*(max B D/(N^2*κ)) := mul_le_mul_of_nonneg_left hShift (by positivity)
      _ = _ := by unfold C₀ H; ring
  have hSplit : (∑ i : Fin (n+1), G i)=(∑ i ∈ I, G i)+(∑ i ∈ J, G i) := by
    simpa only [J,Finset.filter_mem_eq_inter,Finset.univ_inter] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i∈I) G).symm
  constructor
  · change (∑ i : Fin (n+1), G i)≤C₀*Λ*((∑ i ∈ I, F i)+(∑ i ∈ J, H i))
    calc
      _ = _ := hSplit
      _ ≤ (∑ i ∈ I, C₀*Λ*F i)+(∑ i ∈ J, C₀*Λ*H i) :=
        add_le_add (Finset.sum_le_sum hRowCentral) (Finset.sum_le_sum hRowFar)
      _ = _ := by rw [←Finset.mul_sum,←Finset.mul_sum,←mul_add]
  · calc
      _ ≤ C₀*Λ*(E/(N*m)) := mul_le_mul_of_nonneg_left (hTerms n m hm hmN) (by positivity)
      _ = _ := by ring

/-- The derivative and evaluation shift at the first node of either
Christoffel problem. -/
theorem appendix_christoffel_top_node_shift {β : ℝ} (hβ : -1<β) {target : Bool}
    (hPolynomials : AppendixChristoffelPolynomialBounds hβ target) {L : ℝ} ( _hL : 0<L) :
    ∃ a b C E : ℝ, 0<a ∧ 0<b ∧ 0<C ∧ 0<E ∧ ∃ N₀≥(3:ℝ),
      (∀ n : ℕ, let N := (n:ℝ)+1
        a/N≤N*appendixPolynomialWeight hβ (0:Fin (n+1)) ∧
        N*appendixPolynomialWeight hβ (0:Fin (n+1))≤b/N) ∧
      ∀ n m : ℕ, N₀≤(n:ℝ)+1 → 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M := appendixChristoffelMeasure hβ n target
      let y := M.node 0
      let Λ := M.christoffelValue m y
      let R := M.christoffelMinimizer m y
      let z₀ := (shiftedNodes hβ n).value 0
      let z := (articleNodes β hβ (n+1)).value 0
      Λ≤L/(m:ℝ)^2 →
      (∀ x∈uIcc z₀ z, |R.derivative.eval x|≤C*Λ*(m:ℝ)^(3/2:ℝ)*N^(5/2:ℝ) ∧
        |R.derivative.eval x|≤C*N^(5/2:ℝ)) ∧
      |R.eval z-R.eval z₀|≤C*N^(5/2:ℝ)*|z-z₀| ∧
      C*N^(5/2:ℝ)*|z-z₀|≤E/N^2 := by
  obtain ⟨a,b,ha,hb,hWeights⟩ := appendix_christoffel_top_weight hβ
  obtain ⟨B,hB,P,hP,hLocal⟩ := appendix_christoffel_local_kernel_rates hβ hPolynomials
  obtain ⟨Q,hQ,hGeometry⟩ := appendix_christoffel_geometry hβ
  obtain ⟨D,hD,hFine⟩ := appendix_fine_node_error hβ
  let C₀ := B/sqrt a
  let C := C₀*max 1 L
  have hC₀ : 0<C₀ := by unfold C₀; positivity
  have hMax : (1:ℝ)≤max 1 L := le_max_left _ _
  have hC : 0<C := mul_pos hC₀ (zero_lt_one.trans_le hMax)
  have hC₁ : C₀≤C := by
    exact (mul_one C₀).symm.le.trans (mul_le_mul_of_nonneg_left hMax hC₀.le)
  refine ⟨a,b,C,C*D,ha,hb,hC,mul_pos hC hD,max P Q,hP.trans (le_max_left _ _),hWeights,?_⟩
  intro n m hThreshold hm hmHalf N M y Λ R z₀ z hΛUpper
  have hNP : P≤N := (le_max_left _ _).trans hThreshold
  have hNQ : Q≤N := (le_max_right _ _).trans hThreshold
  have hN₁ : (1:ℝ)≤N := (by norm_num : (1:ℝ)≤3).trans (hP.trans hNP)
  have hN : 0<N := zero_lt_one.trans_le hN₁
  have hm₁ : (1:ℝ)≤m := by exact_mod_cast hm
  have hmR : (0:ℝ)<m := zero_lt_one.trans_le hm₁
  have hΛ : 0<Λ := inv_pos_of_pos (M.christoffelKernel_pos hm y)
  have hSize : Λ*(m:ℝ)^2≤L := (le_div_iff₀ (sq_pos_of_pos hmR)).mp hΛUpper
  have hmr : (m:ℝ)^(3/2:ℝ)=(m:ℝ)*sqrt m := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,rpow_add hmR,rpow_one,←sqrt_eq_rpow]
  have hNr : N^(5/2:ℝ)=N^2*sqrt N := by
    rw [show (5/2:ℝ)=((2:ℕ):ℝ)+1/2 by norm_num,rpow_add hN,rpow_natCast,←sqrt_eq_rpow]
  have hRootM : sqrt (m:ℝ)≤m := sqrt_le_self_iff.mpr (Or.inr hm₁)
  have hRootN : sqrt N≤N := sqrt_le_self_iff.mpr (Or.inr hN₁)
  have hCentral := (hGeometry n hNQ).1
  let w := appendixPolynomialWeight hβ (0:Fin (n+1))
  let s := sqrt (N*w)
  let K := M.christoffelPolynomial m y
  have hs : 0<s := sqrt_pos_of_pos (mul_pos hN (appendix_christoffel_weight_pos hβ _))
  have hRootRatio : sqrt a/sqrt N≤s := by
    have h := sqrt_le_sqrt (hWeights n).1
    rwa [sqrt_div ha.le] at h
  have hInv : s⁻¹≤sqrt N/sqrt a := by
    have h := inv_anti₀ (div_pos (sqrt_pos_of_pos ha) (sqrt_pos_of_pos hN)) hRootRatio
    rwa [inv_div] at h
  have hMult (x : ℝ) (hx : x∈uIcc z₀ z) :
      |R.derivative.eval x|≤C₀*Λ*((m:ℝ)*sqrt m)*(N^2*sqrt N) := by
    have h := ((hLocal n m hNP hm hmHalf 0 x hx).2 hCentral).2.2
    have hK : s*|K.derivative.eval x|≤B*m*sqrt m*N^2 := by simpa only [Fin.val_zero,Nat.cast_zero,
      zero_add,div_one] using h
    have hR := (M.christoffelMinimizer_eval_derivative m x y).2
    change R.derivative.eval x=Λ*K.derivative.eval x at hR
    calc
      _ = Λ*((s*|K.derivative.eval x|)*s⁻¹) := by
        rw [hR,abs_mul,abs_of_pos hΛ]
        field_simp [hs.ne']
      _ ≤ Λ*((B*m*sqrt m*N^2)*(sqrt N/sqrt a)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hK hInv (inv_nonneg.mpr hs.le) (by positivity)) hΛ.le
      _ = _ := by unfold C₀; ring
  have hLocal' (x : ℝ) (hx : x∈uIcc z₀ z) :
      |R.derivative.eval x|≤C*Λ*(m:ℝ)^(3/2:ℝ)*N^(5/2:ℝ) ∧
        |R.derivative.eval x|≤C*N^(5/2:ℝ) := by
    have hLambdaM : Λ*((m:ℝ)*sqrt m)≤L := by
      calc
        _ ≤ Λ*((m:ℝ)*m) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hRootM hmR.le) hΛ.le
        _ = Λ*(m:ℝ)^2 := by ring
        _ ≤ L := hSize
    rw [hmr,hNr]
    constructor
    · calc
        _ ≤ C₀*Λ*((m:ℝ)*sqrt m)*(N^2*sqrt N) := hMult x hx
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₁ hΛ.le) (by positivity)) (by positivity)
    · calc
        _ ≤ (C₀*(Λ*((m:ℝ)*sqrt m)))*(N^2*sqrt N) := (hMult x hx).trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hLambdaM.trans (le_max_right _ _)) hC₀.le) (by positivity)
  have hDeriv (x : ℝ) (_ : x∈uIcc z₀ z) :
      HasDerivWithinAt (fun t : ℝ => R.eval t) (R.derivative.eval x) (uIcc z₀ z) x :=
    (R.hasDerivAt x).hasDerivWithinAt
  have hBnd (x : ℝ) (hx : x∈uIcc z₀ z) : ‖R.derivative.eval x‖≤C*N^(5/2:ℝ) := by
    rw [Real.norm_eq_abs]
    exact (hLocal' x hx).2
  refine ⟨hLocal',?_,?_⟩
  · simpa only [Real.norm_eq_abs] using (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hDeriv hBnd (convex_uIcc z₀ z) left_mem_uIcc right_mem_uIcc)
  · have hLocation : (1/4:ℝ)≤z₀ := (by norm_num : (1/4:ℝ)≤1/2).trans
      ((appendix_mem_christoffel_central hβ).mp hCentral)
    have hShift : |z-z₀|≤D/N^5 := by
      simpa only [Fin.val_zero,Nat.cast_zero,zero_add,mul_one] using hFine n 0 hLocation
    rw [hNr]
    calc
      _ ≤ C*(N^2*sqrt N)*(D/N^5) := mul_le_mul_of_nonneg_left hShift (by positivity)
      _ ≤ C*(N^2*N)*(D/N^5) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRootN (sq_nonneg N)) hC.le) (by positivity)
      _ = _ := by field_simp [hN.ne']

end
end PersymmetricExtremals
