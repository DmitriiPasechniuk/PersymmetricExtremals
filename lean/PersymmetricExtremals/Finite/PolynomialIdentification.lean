import PersymmetricExtremals.Finite.Fiber
import Mathlib.Algebra.Polynomial.RingDivision

/-! The node product is identified with a proposed classical
polynomial by monicity, degree and every root. Its
positive affine change has the full polynomial normalization.
Source: coprime linear-factor divisibility and monic polynomial uniqueness.
-/
namespace PersymmetricExtremals.Finite.Nodes
noncomputable section
open Polynomial
open scoped BigOperators

/-- The node polynomial is monic.
-/
theorem monic {N:ℕ} (S: PersymmetricExtremals.Finite.Nodes N) : S.polynomial.Monic :=
  monic_prod_X_sub_C S.value Finset.univ

/-- The degree of the node polynomial is the matrix dimension.
-/
theorem natDegree {N:ℕ} (S: PersymmetricExtremals.Finite.Nodes N) : S.polynomial.natDegree=N := by
  simp only [PersymmetricExtremals.Finite.Nodes.polynomial,
    natDegree_prod_of_monic Finset.univ (fun i=>X-C (S.value i))
      (fun i _=>monic_X_sub_C (S.value i)),natDegree_X_sub_C,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]

/-- A monic polynomial of degree `N` vanishing at all prescribed nodes is the node polynomial.
-/
theorem eq_polynomial {N:ℕ} (S: PersymmetricExtremals.Finite.Nodes N) {p:Polynomial ℝ} (hp:p.Monic)
    (hdeg:p.natDegree=N) (hroot:∀i,p.eval (S.value i)=0) : p=S.polynomial := by
  classical
  -- Divisibility uses every finite node.
  have hd:S.polynomial∣p :=
    Finset.prod_dvd_of_coprime
      (fun i _ j _ hij=>pairwise_coprime_X_sub_C S.strictAnti.injective hij)
      (fun i _=>dvd_iff_isRoot.mpr (hroot i))
  exact eq_of_monic_of_dvd_of_natDegree_le S.monic hp hd (by rw [hdeg,S.natDegree])

end
end PersymmetricExtremals.Finite.Nodes
