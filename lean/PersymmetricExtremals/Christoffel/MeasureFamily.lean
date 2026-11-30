import PersymmetricExtremals.Christoffel.MeasurePolynomial
import Mathlib.MeasureTheory.Measure.Support

namespace PersymmetricExtremals.Christoffel

open Polynomial Real Set MeasureTheory Filter
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ} (hμ : ∀ᵐ x ∂μ, x∈Icc L 1)
variable {N : ℕ}

/-- Fewer than (N) degrees and (N) distinct support points make the polynomial norm positive. -/
theorem pairing_self_pos_of_support (z : Fin N ↪ ℝ) (hZ : ∀ j, z j∈μ.support)
    (p : ℝ[X]) (hp : p≠0) (hd : p.natDegree<N) : 0<pairing hμ p p := by
  by_contra! h
  have hZero : pairing hμ p p=0 := le_antisymm h (pairing_self_nonneg hμ p)
  rw [pairing_eq_integral] at hZero
  have hInt : Integrable (fun x => p.eval x*p.eval x) μ :=
    integrable_continuous_on_support hμ (p.continuous.mul p.continuous).continuousOn
  have hAE : (fun x => p.eval x*p.eval x)=ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => mul_self_nonneg _) hInt).mp hZero
  have hSet : {x | p.eval x=0} ∈ ae μ := by
    filter_upwards [hAE] with x hx
    exact mul_self_eq_zero.mp hx
  have hClosed : IsClosed {x | p.eval x=0} := isClosed_eq p.continuous continuous_const
  have hSupport := Measure.support_subset_of_isClosed hClosed hSet
  apply hp
  exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p z.injective
    (fun j => hSupport (hZ j)) (by simpa using hd)

/-- Gram–Schmidt before normalization, performed directly in the polynomial ring. -/
def monicOrthogonalPolynomial (m : ℕ) : ℝ[X] :=
  X^m-∑ j : Fin m, (pairing hμ (monicOrthogonalPolynomial j.val) (X^m)/
    pairing hμ (monicOrthogonalPolynomial j.val) (monicOrthogonalPolynomial j.val)) •
      monicOrthogonalPolynomial j.val
termination_by m
decreasing_by all_goals exact j.isLt

theorem monic_orthogonal_degree (m : ℕ) : IsMonicOfDegree (monicOrthogonalPolynomial hμ m) m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [monicOrthogonalPolynomial]
    let q := ∑ j : Fin m, (pairing hμ (monicOrthogonalPolynomial hμ j.val) (X^m)/
      pairing hμ (monicOrthogonalPolynomial hμ j.val) (monicOrthogonalPolynomial hμ j.val)) •
        monicOrthogonalPolynomial hμ j.val
    change IsMonicOfDegree (X^m-q) m
    have hQ : q.natDegree≤m := by
      refine (natDegree_sum_le ..).trans (Finset.sup_le fun j _ => ?_)
      exact (natDegree_smul_le ..).trans ((ih j.val j.isLt).natDegree_eq.trans_le j.isLt.le)
    have hC : q.coeff m=0 := by
      dsimp only [q]
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j _
      rw [coeff_smul,coeff_eq_zero_of_natDegree_lt ((ih j.val j.isLt).natDegree_eq.trans_lt j.isLt),smul_zero]
    apply (isMonicOfDegree_iff _ _).mpr
    refine ⟨(natDegree_sub_le ..).trans (max_le ?_ hQ),?_⟩
    · rw [natDegree_pow,natDegree_X,mul_one]
    · rw [coeff_sub,coeff_X_pow,ite_eq_left rfl,hC,sub_zero]

theorem monic_orthogonal_lt (z : Fin N ↪ ℝ) (hZ : ∀ j, z j∈μ.support) {m : ℕ} (hm : m<N) :
    ∀ j<m, pairing hμ (monicOrthogonalPolynomial hμ j) (monicOrthogonalPolynomial hμ m)=0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro j hj
    let g := monicOrthogonalPolynomial hμ
    let f (k : Fin m) := pairing hμ (g k.val) (X^m)/pairing hμ (g k.val) (g k.val)
    let i : Fin m := ⟨j,hj⟩
    have hPos : 0<pairing hμ (g j) (g j) :=
      pairing_self_pos_of_support hμ z hZ _ (monic_orthogonal_degree hμ j).monic.ne_zero
        ((monic_orthogonal_degree hμ j).natDegree_eq.trans_lt (hj.trans hm))
    have hRec : g m=X^m-(∑ k : Fin m, f k • g k.val) := by
      unfold g f
      rw [monicOrthogonalPolynomial]
    change pairing hμ (g j) (g m)=0
    rw [hRec,pairing_sub_right]
    change pairing hμ (g j) (X^m)-pairingLinear hμ (g j) (∑ k : Fin m, f k • g k.val)=0
    simp only [map_sum,map_smul,smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · change pairing hμ (g j) (X^m)-
        (pairing hμ (g j) (X^m)/pairing hμ (g j) (g j))*pairing hμ (g j) (g j)=0
      rw [div_mul_cancel₀ _ hPos.ne',sub_self]
    · intro k _ hk
      change f k*pairing hμ (g j) (g k.val)=0
      have hNe : k.val≠j := fun h => hk (Fin.ext h)
      rcases lt_or_gt_of_ne hNe with h | h
      · have hP : pairing hμ (g k.val) (g j)=0 := ih j hj (hj.trans hm) k.val h
        rw [pairing_comm hμ (g j),hP,mul_zero]
      · have hP : pairing hμ (g j) (g k.val)=0 := ih k.val k.isLt (k.isLt.trans hm) j h
        rw [hP,mul_zero]
    · simp

/-- The canonical initial segment exists whenever the support has at least (N) points. -/
def canonicalPolynomialFamily (z : Fin N ↪ ℝ) (hZ : ∀ j, z j∈μ.support) :
    PolynomialFamily μ N := by
  let g := monicOrthogonalPolynomial hμ
  let a (j : Fin N) := (sqrt (pairing hμ (g j.val) (g j.val)))⁻¹
  have hG (j : Fin N) : IsMonicOfDegree (g j.val) j.val := monic_orthogonal_degree hμ j.val
  have hPos (j : Fin N) : 0<pairing hμ (g j.val) (g j.val) :=
    pairing_self_pos_of_support hμ z hZ _ (hG j).monic.ne_zero
      ((hG j).natDegree_eq.trans_lt j.isLt)
  have ha (j : Fin N) : 0<a j := inv_pos_of_pos (sqrt_pos.mpr (hPos j))
  refine ⟨fun j => a j • g j.val,?_,?_,?_⟩
  · intro j
    rw [smul_eq_C_mul,natDegree_C_mul (ha j).ne']
    exact (hG j).natDegree_eq
  · intro j
    rw [smul_eq_C_mul,leadingCoeff_mul,leadingCoeff_C,(hG j).leadingCoeff_eq,mul_one]
    exact ha j
  · intro i j
    rw [←pairing_eq_integral hμ,pairing_mul_C_left,pairing_mul_C_right]
    by_cases h : i=j
    · subst j
      rw [ite_eq_left rfl,←mul_assoc,←pow_two]
      dsimp only [a]
      rw [inv_pow,sq_sqrt (hPos i).le,inv_mul_cancel₀ (hPos i).ne']
    · rw [ite_eq_right h]
      have hG' : pairing hμ (g i.val) (g j.val)=0 := by
        rcases lt_or_gt_of_ne h with hij | hji
        · exact monic_orthogonal_lt hμ z hZ j.isLt i.val hij
        · rw [pairing_comm]
          exact monic_orthogonal_lt hμ z hZ i.isLt j.val hji
      rw [hG',mul_zero,mul_zero]

/-- At finite full support, the monic nodal polynomial gives zero minimum. -/
theorem monic_minimum_at_full_support (z : Fin N ↪ ℝ) (hz : μ.support=Set.range z) :
    let R := ∏ j : Fin N, (X-C (z j))
    IsLeast {s : ℝ | ∃ p : ℝ[X], IsMonicOfDegree p N ∧ s=pairing hμ p p} 0 ∧
      IsMonicOfDegree R N ∧ pairing hμ R R=0 := by
  let R : ℝ[X] := ∏ j : Fin N, (X-C (z j))
  have hD : R.natDegree=N := by
    unfold R
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (z j)]
    simp
  have hM : R.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (z j)
  have hR : pairing hμ R R=0 := by
    rw [pairing_eq_integral]
    have hE : (fun x => R.eval x*R.eval x)=ᵐ[μ] 0 := by
      filter_upwards [μ.support_mem_ae] with x hx
      obtain ⟨j,rfl⟩ := hz ▸ hx
      have h : R.eval (z j)=0 := by
        unfold R
        rw [eval_prod]
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp
      rw [h,mul_zero]
      rfl
    rw [integral_congr_ae hE]
    exact integral_zero _ _
  change IsLeast _ 0 ∧ IsMonicOfDegree R N ∧ pairing hμ R R=0
  exact ⟨⟨⟨R,⟨hD,hM⟩,hR.symm⟩,by rintro s ⟨p,_,rfl⟩; exact pairing_self_nonneg hμ p⟩,
    ⟨hD,hM⟩,hR⟩

end
end PersymmetricExtremals.Christoffel
