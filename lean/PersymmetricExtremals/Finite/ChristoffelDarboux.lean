import PersymmetricExtremals.Finite.ChristoffelVariational

namespace PersymmetricExtremals.Finite.DiscreteMeasure

open Polynomial Real InnerProductSpace
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} (M : DiscreteMeasure (n+1))

/-- The Christoffel–Darboux identity comes from the finite Jacobi recurrence. -/
theorem christoffel_darboux {m : ℕ} (hm : m≤n) (x y : ℝ) :
    let p (j : ℕ) := normalizedLeading M.reconstructed j
    let a := recurrenceLink M.reconstructed m
    (x-y)*M.christoffelKernel m x y=
      a*((p m).eval x*(p (m-1)).eval y-(p (m-1)).eval x*(p m).eval y) := by
  let J := M.reconstructed
  let p (j : ℕ) := normalizedLeading J j
  let a := recurrenceLink J
  let F (j : ℕ) := a j*((p j).eval x*(p (j-1)).eval y-(p (j-1)).eval x*(p j).eval y)
  have hStep (j : ℕ) (hj : j<m) :
      (x-y)*((p j).eval x*(p j).eval y)=F (j+1)-F j := by
    have hR (t : ℝ) :
        a (j+1)*(p (j+1)).eval t+J.data.b j*(p j).eval t+
          a j*(p (j-1)).eval t=t*(p j).eval t := by
      simpa only [RingHom.id_apply,eval₂_id] using
        normalizedLeading_recurrence_eval J M.reconstructed_irreducible (RingHom.id ℝ) t (hj.trans_le hm)
    simp only [F,Nat.add_sub_cancel]
    linear_combination (p j).eval x*hR y-(p j).eval y*hR x
  have hSum (k : ℕ) : (∑ j ∈ Finset.range k, (F (j+1)-F j))=F k-F 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  have hZero : F 0=0 := by simp [F,a]
  change (x-y)*M.christoffelKernel m x y=F m
  rw [M.christoffelKernel_sum,Finset.mul_sum]
  change (∑ j ∈ Finset.range m, (x-y)*((p j).eval x*(p j).eval y))=F m
  calc
    _ = (∑ j ∈ Finset.range m, (F (j+1)-F j)) :=
      Finset.sum_congr rfl fun j hj => hStep j (Finset.mem_range.mp hj)
    _ = _ := by rw [hSum,hZero,sub_zero]

/-- Both signed centered moments of the variational minimizer. -/
theorem christoffel_centered_moments {m : ℕ} (h₀ : 0<m) (hm : m≤n) (y : ℝ) :
    let p (j : ℕ) := normalizedLeading M.reconstructed j
    let a := recurrenceLink M.reconstructed m
    let Λ := M.christoffelValue m y
    let R := M.christoffelMinimizer m y
    (∑ k, M.weight k*(M.node k-y)*(R.eval (M.node k))^2)=
        -(Λ^2*a*(p m).eval y*(p (m-1)).eval y) ∧
      (∑ k, M.weight k*(M.node k-y)^2*(R.eval (M.node k))^2)=
        Λ^2*a^2*((p m).eval y^2+(p (m-1)).eval y^2) := by
  let J := M.reconstructed
  let i : Fin (n+1) := ⟨m,by omega⟩
  let j : Fin (n+1) := ⟨m-1,by omega⟩
  let p := normalizedLeading J m
  let q := normalizedLeading J (m-1)
  let a := recurrenceLink J m
  let Λ := M.christoffelValue m y
  let R := M.christoffelMinimizer m y
  let K := M.christoffelPolynomial m y
  let D := a • (q.eval y • p-p.eval y • q)
  let P := M.polynomialBasis i
  let Q := M.polynomialBasis j
  let V := M.evaluate K
  have hp : p=M.orthogonalPolynomial i := normalizedLeading_eq_orthogonalPolynomial M i
  have hq : q=M.orthogonalPolynomial j := normalizedLeading_eq_orthogonalPolynomial M j
  have hP : M.evaluation p=P := by rw [hp]; exact M.evaluate_orthogonalPolynomial i
  have hQ : M.evaluation q=Q := by rw [hq]; exact M.evaluate_orthogonalPolynomial j
  have hV : (M.christoffelPolynomial m y).natDegree<m := M.christoffelPolynomial_degree m h₀ y
  have hPK : inner ℝ P V=0 := M.polynomialBasis_orthogonal_lower hV
  have hQK : inner ℝ Q V=q.eval y := by
    rw [←hQ,real_inner_comm]
    exact M.christoffel_reproducing (hm.trans (Nat.le_succ n)) y q
      ((normalizedLeading_degree_le _ _).trans_lt (Nat.sub_lt h₀ (by decide)))
  have hij : i≠j := by intro H; have H' := congrArg (fun k : Fin (n+1) => k.val) H; dsimp [i,j] at H'; omega
  have hPP : inner ℝ P P=1 := by simp [P]
  have hQQ : inner ℝ Q Q=1 := by simp [Q]
  have hPQ : inner ℝ P Q=0 := by simp [P,Q,M.polynomialBasis.inner_eq_ite,hij]
  have hQP : inner ℝ Q P=0 := by rw [real_inner_comm]; exact hPQ
  have hD (x : ℝ) : D.eval x=(x-y)*K.eval x := by
    have h := M.christoffel_darboux hm x y
    change (x-y)*K.eval x=a*(p.eval x*q.eval y-q.eval x*p.eval y) at h
    rw [h]
    simp only [D,eval_smul,eval_sub,smul_eq_mul]
    ring
  have hR (x : ℝ) : R.eval x=Λ*K.eval x := by
    change (Λ • K).eval x=_
    simp only [eval_smul,smul_eq_mul]
  have hInner : inner ℝ (M.evaluate D) (M.evaluate K)=-(a*p.eval y*q.eval y) := by
    change inner ℝ (M.evaluation D) V=_
    simp only [D,map_smul,map_sub,inner_sub_left,real_inner_smul_left,hP,hQ,hPK,hQK,mul_zero,zero_sub]
    ring
  have hNorm : M.polynomialSquareMass D=a^2*((p.eval y)^2+(q.eval y)^2) := by
    rw [M.square_mass_eq_inner]
    change inner ℝ (M.evaluation D) (M.evaluation D)=_
    simp only [D,map_smul,map_sub,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hP,hQ,hPP,hQQ,hPQ,hQP,mul_zero,mul_one,sub_zero,zero_sub]
    ring
  change (∑ k, M.weight k*(M.node k-y)*(R.eval (M.node k))^2)=-(Λ^2*a*p.eval y*q.eval y) ∧
    (∑ k, M.weight k*(M.node k-y)^2*(R.eval (M.node k))^2)=Λ^2*a^2*((p.eval y)^2+(q.eval y)^2)
  constructor
  · calc
      _ = Λ^2*inner ℝ (M.evaluate D) (M.evaluate K) := by
        rw [M.inner_evaluate,Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hD,hR]
        ring
      _ = _ := by rw [hInner]; ring
  · calc
      _ = Λ^2*M.polynomialSquareMass D := by
        unfold polynomialSquareMass
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hD,hR]
        ring
      _ = _ := by rw [hNorm]; ring

end
end PersymmetricExtremals.Finite.DiscreteMeasure
