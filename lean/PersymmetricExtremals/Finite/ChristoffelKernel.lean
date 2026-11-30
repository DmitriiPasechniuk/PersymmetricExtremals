import PersymmetricExtremals.Finite.NormalizedPolynomialRecurrence

namespace PersymmetricExtremals.Finite.DiscreteMeasure

open Polynomial Real InnerProductSpace
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} (M : DiscreteMeasure (n+1))

/-- The finite Christoffel–Darboux kernel as a polynomial in the first variable. -/
def christoffelPolynomial (m : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range m, (normalizedLeading M.reconstructed j).eval y • normalizedLeading M.reconstructed j

/-- The exact Christoffel–Darboux kernel. -/
def christoffelKernel (m : ℕ) (x y : ℝ) : ℝ := (M.christoffelPolynomial m y).eval x

/-- The Christoffel function is the reciprocal diagonal kernel. -/
def christoffelValue (m : ℕ) (y : ℝ) : ℝ := (M.christoffelKernel m y y)⁻¹

/-- The minimizing polynomial in the Christoffel variational problem. -/
def christoffelMinimizer (m : ℕ) (y : ℝ) : ℝ[X] :=
  M.christoffelValue m y • M.christoffelPolynomial m y

/-- The polynomial squared norm in the finite measure. -/
def polynomialSquareMass (p : ℝ[X]) : ℝ :=
  ∑ k : Fin (n+1), M.weight k*(p.eval (M.node k))^2

theorem square_mass_eq_inner (p : ℝ[X]) :
    M.polynomialSquareMass p=inner ℝ (M.evaluate p) (M.evaluate p) := by
  rw [M.inner_evaluate]
  unfold polynomialSquareMass
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem christoffelKernel_sum (m : ℕ) (x y : ℝ) :
    M.christoffelKernel m x y=
      ∑ j ∈ Finset.range m, (normalizedLeading M.reconstructed j).eval x*
        (normalizedLeading M.reconstructed j).eval y := by
  unfold christoffelKernel christoffelPolynomial
  simp only [eval_finsetSum,eval_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem christoffelPolynomial_degree (m : ℕ) (hm : 0<m) (y : ℝ) :
    (M.christoffelPolynomial m y).natDegree<m := by
  apply Nat.lt_of_le_pred hm
  unfold christoffelPolynomial
  refine (natDegree_sum_le ..).trans (Finset.sup_le fun j hj => ?_)
  exact ((natDegree_smul_le ..).trans (normalizedLeading_degree_le _ _)).trans
    (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))

theorem christoffelKernel_pos {m : ℕ} (hm : 0<m) (y : ℝ) :
    0<M.christoffelKernel m y y := by
  rw [M.christoffelKernel_sum]
  have h0 : 0∈Finset.range m := Finset.mem_range.mpr hm
  have H := Finset.single_le_sum (f := fun j : ℕ =>
    (normalizedLeading M.reconstructed j).eval y*(normalizedLeading M.reconstructed j).eval y)
    (fun j _ => mul_self_nonneg _) h0
  rw [normalizedLeading_zero,eval_one,one_mul] at H
  exact zero_lt_one.trans_le H

private theorem bounded_polynomial_expansion (p : ℝ[X]) (hp : p.natDegree<n+1) :
    p=∑ i : Fin (n+1), inner ℝ (M.polynomialBasis i) (M.evaluate p) • M.orthogonalPolynomial i := by
  let v := M.evaluate p
  let Q := ∑ i : Fin (n+1), inner ℝ (M.polynomialBasis i) v • M.orthogonalPolynomial i
  have hQ : Q.natDegree<n+1 := by
    apply Nat.lt_succ_of_le
    refine (natDegree_sum_le ..).trans (Finset.sup_le fun i _ => ?_)
    exact (natDegree_smul_le ..).trans (by rw [(M.orthogonalPolynomial_degree i).1]; omega)
  apply M.evaluate_injective hp hQ
  change v=M.evaluation Q
  simp only [Q,map_sum,map_smul]
  change _=∑ i, inner ℝ (M.polynomialBasis i) v • M.evaluate (M.orthogonalPolynomial i)
  simp only [M.evaluate_orthogonalPolynomial]
  exact (M.polynomialBasis.sum_repr' v).symm

/-- A bounded-degree polynomial is reproduced by the finite kernel. -/
theorem christoffel_reproducing {m : ℕ} (hm : m≤n+1)
    (y : ℝ) (p : ℝ[X]) (hp : p.natDegree<m) :
    inner ℝ (M.evaluate (M.christoffelPolynomial m y)) (M.evaluate p)=p.eval y := by
  let d (j : ℕ) := normalizedLeading M.reconstructed j
  let L := Finset.univ.filter (fun i : Fin (n+1) => i.val<m)
  have hPoly : M.christoffelPolynomial m y=
      ∑ i ∈ L, (M.orthogonalPolynomial i).eval y • M.orthogonalPolynomial i := by
    let f (j : ℕ) := (d j).eval y • d j
    have hMask : (Finset.range (n+1)).filter (fun j => j<m)=Finset.range m := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      exact ⟨fun h => h.2,fun h => ⟨h.trans_le hm,h⟩⟩
    change (∑ j ∈ Finset.range m, f j)=_
    rw [←hMask,Finset.sum_filter,←Fin.sum_univ_eq_sum_range (fun j => if j<m then f j else 0)]
    unfold L
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]
    rw [show d i.val=M.orthogonalPolynomial i from normalizedLeading_eq_orthogonalPolynomial M i]
  let v := M.evaluate p
  have hExpand := congrArg (fun q : ℝ[X] => q.eval y) (M.bounded_polynomial_expansion p (hp.trans_le hm))
  simp only [eval_finsetSum,eval_smul,smul_eq_mul] at hExpand
  rw [hPoly]
  change inner ℝ (M.evaluation (∑ i ∈ L, (M.orthogonalPolynomial i).eval y • M.orthogonalPolynomial i)) v=_
  rw [map_sum,sum_inner]
  simp only [map_smul]
  change (∑ i ∈ L, inner ℝ ((M.orthogonalPolynomial i).eval y • M.evaluate (M.orthogonalPolynomial i)) v)=_
  simp only [real_inner_smul_left,M.evaluate_orthogonalPolynomial]
  rw [hExpand]
  unfold L
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val<m
  · rw [ite_eq_left hi]
    exact mul_comm _ _
  · have hZero : inner ℝ (M.polynomialBasis i) v=0 :=
      M.polynomialBasis_orthogonal_lower (hp.trans_le (le_of_not_gt hi))
    rw [ite_eq_right hi,hZero,zero_mul]

end
end PersymmetricExtremals.Finite.DiscreteMeasure
