import PersymmetricExtremals.Christoffel.MeasureVariational

namespace PersymmetricExtremals.Christoffel.PolynomialFamily

open Polynomial Set MeasureTheory
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ} (hμ : ∀ᵐ x ∂μ, x∈Icc L 1)
variable {m : ℕ} (P : PolynomialFamily μ (m+1))

omit [IsProbabilityMeasure μ] in
theorem kernel_sum_castSucc (x y : ℝ) :
    P.kernel m x y=∑ j : Fin m, (P.polynomial j.castSucc).eval x*(P.polynomial j.castSucc).eval y := by
  rw [P.kernel_sum,Finset.sum_filter,Fin.sum_univ_castSucc]
  have hLast : ¬(Fin.last m).val<m := by simp
  rw [ite_eq_right hLast,add_zero]
  exact Finset.sum_congr rfl fun j _ => ite_eq_left j.isLt

/-- Multiplication by the coordinate is symmetric for the product integral. -/
private def coordinateEntry (i j : Fin (m+1)) : ℝ :=
  pairing hμ (P.polynomial i) (X*P.polynomial j)

private theorem coordinateEntry_symm (i j : Fin (m+1)) :
    P.coordinateEntry hμ i j=P.coordinateEntry hμ j i := by
  change polynomialIntegral hμ (P.polynomial i*(X*P.polynomial j))=
    polynomialIntegral hμ (P.polynomial j*(X*P.polynomial i))
  congr 1
  ring

private theorem coordinateExpansion (j : Fin m) (x : ℝ) :
    x*(P.polynomial j.castSucc).eval x=
      ∑ i : Fin (m+1), P.coordinateEntry hμ i j.castSucc*(P.polynomial i).eval x := by
  let p := P.polynomial j.castSucc
  have hD : (X*p).natDegree<m+1 := (natDegree_mul_le ..).trans_lt (by
    rw [natDegree_X,show p.natDegree=j.val from P.degree j.castSucc]
    omega)
  have h := congrArg (fun q : ℝ[X] => q.eval x) (P.expansion hμ (X*p) hD)
  simpa only [eval_mul,eval_X,eval_finsetSum,eval_smul,smul_eq_mul,coordinateEntry,p] using h

private theorem coordinate_last_sum (h₀ : 0<m) (x y : ℝ) :
    let j : Fin m := ⟨m-1,Nat.sub_lt h₀ (by decide)⟩
    (∑ k : Fin m, P.coordinateEntry hμ (Fin.last m) k.castSucc*
      (P.polynomial (Fin.last m)).eval x*(P.polynomial k.castSucc).eval y)=
      P.coupling m*(P.polynomial (Fin.last m)).eval x*(P.polynomial j.castSucc).eval y := by
  let i := Fin.last m
  let j : Fin m := ⟨m-1,Nat.sub_lt h₀ (by decide)⟩
  let p := P.polynomial i
  let q := P.polynomial j.castSucc
  let a := P.coupling m
  have hq : q≠0 := leadingCoeff_ne_zero.mp (P.leading_pos j.castSucc).ne'
  have hp : p≠0 := leadingCoeff_ne_zero.mp (P.leading_pos i).ne'
  have ha : 0<a := P.coupling_pos h₀ (Nat.lt_succ_self m)
  have haDef : a=q.leadingCoeff/p.leadingCoeff := P.coupling_eq h₀ (Nat.lt_succ_self m)
  have hDeg : (X*q).natDegree=m := by
    rw [natDegree_X_mul hq,show q.natDegree=m-1 from P.degree j.castSucc]
    omega
  have hDo : (a • p).natDegree=m := by
    rw [smul_eq_C_mul,natDegree_C_mul ha.ne']
    exact P.degree i
  have hL : (X*q).leadingCoeff=(a • p).leadingCoeff := by
    rw [leadingCoeff_mul,leadingCoeff_X,one_mul,smul_eq_C_mul,leadingCoeff_mul,leadingCoeff_C,
      haDef,div_mul_cancel₀ _ (P.leading_pos i).ne']
  have hD : (X*q-a • p).natDegree<m := by
    by_cases hZero : X*q-a • p=0
    · rw [hZero,natDegree_zero]
      exact h₀
    have hX : X*q≠0 := mul_ne_zero X_ne_zero hq
    have hAp : a • p≠0 := smul_ne_zero ha.ne' hp
    have hDeq : (X*q).degree=(a • p).degree := by
      rw [degree_eq_natDegree hX,degree_eq_natDegree hAp,hDeg,hDo]
    have H := degree_sub_lt_left hDeq hX hL
    exact (natDegree_lt_iff_degree_lt hZero).mpr (by rwa [degree_eq_natDegree hX,hDeg] at H)
  have hE : P.coordinateEntry hμ i j.castSucc=a := by
    have H : pairing hμ p (X*q-a • p)=0 := P.orthogonal_lower hμ i _ hD
    rw [pairing_sub_right,pairing_mul_C_right] at H
    change P.coordinateEntry hμ i j.castSucc-a*pairing hμ (P.polynomial i) (P.polynomial i)=0 at H
    rw [P.pairing_eq_ite hμ,ite_eq_left rfl,mul_one,sub_eq_zero] at H
    exact H
  have hOther (k : Fin m) (hk : k≠j) : P.coordinateEntry hμ i k.castSucc=0 := by
    apply P.orthogonal_lower hμ i
    refine (natDegree_mul_le ..).trans_lt ?_
    rw [natDegree_X,P.degree]
    have hne : k.val≠j.val := fun h => hk (Fin.ext h)
    dsimp only [j,i,Fin.val_last,Fin.val_castSucc] at hne ⊢
    omega
  change (∑ k : Fin m, P.coordinateEntry hμ i k.castSucc*(P.polynomial i).eval x*
    (P.polynomial k.castSucc).eval y)=a*(P.polynomial i).eval x*(P.polynomial j.castSucc).eval y
  rw [Finset.sum_eq_single j]
  · rw [hE]
  · intro k _ hk
    rw [hOther k hk,zero_mul,zero_mul]
  · simp

include hμ in
/-- Christoffel–Darboux for the orthonormal polynomials of an arbitrary compact probability measure. -/
theorem darboux (h₀ : 0<m) (x y : ℝ) :
    let j : Fin m := ⟨m-1,Nat.sub_lt h₀ (by decide)⟩
    (x-y)*P.kernel m x y=P.coupling m*((P.polynomial (Fin.last m)).eval x*
      (P.polynomial j.castSucc).eval y-(P.polynomial j.castSucc).eval x*(P.polynomial (Fin.last m)).eval y) := by
  let i := Fin.last m
  let j : Fin m := ⟨m-1,Nat.sub_lt h₀ (by decide)⟩
  let p := P.polynomial i
  let q := P.polynomial j.castSucc
  let a := P.coupling m
  let F (u v : ℝ) (k l : Fin m) :=
    P.coordinateEntry hμ k.castSucc l.castSucc*(P.polynomial k.castSucc).eval u*
      (P.polynomial l.castSucc).eval v
  let S (u v : ℝ) := ∑ l : Fin m, ∑ k : Fin m, F u v k l
  have hPart (u v : ℝ) : u*P.kernel m u v=S u v+a*p.eval u*q.eval v := by
    rw [P.kernel_sum_castSucc,Finset.mul_sum]
    calc
      _ = ∑ l : Fin m, ∑ k : Fin (m+1), P.coordinateEntry hμ k l.castSucc*
        (P.polynomial k).eval u*(P.polynomial l.castSucc).eval v := by
        apply Finset.sum_congr rfl
        intro l _
        rw [←mul_assoc,P.coordinateExpansion hμ l u,Finset.sum_mul]
      _ = _ := by
        simp_rw [Fin.sum_univ_castSucc,Finset.sum_add_distrib]
        change S u v+_=S u v+a*p.eval u*q.eval v
        rw [P.coordinate_last_sum hμ h₀ u v]
  have hS : S x y=S y x := by
    unfold S
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    unfold F
    rw [P.coordinateEntry_symm hμ k.castSucc l.castSucc]
    ring
  have hK : P.kernel m x y=P.kernel m y x := by
    rw [P.kernel_sum_castSucc,P.kernel_sum_castSucc]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  change (x-y)*P.kernel m x y=a*(p.eval x*q.eval y-q.eval x*p.eval y)
  rw [sub_mul,hPart x y,show y*P.kernel m x y=y*P.kernel m y x by rw [hK],hPart y x,hS]
  ring

end
end PersymmetricExtremals.Christoffel.PolynomialFamily
