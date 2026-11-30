import PersymmetricExtremals.Finite.ChristoffelKernel
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

namespace PersymmetricExtremals.Finite.DiscreteMeasure

open Polynomial Real InnerProductSpace
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} (M : DiscreteMeasure (n+1))

private theorem square_mass_nonneg (p : ℝ[X]) : 0≤M.polynomialSquareMass p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (M.positive i).le (sq_nonneg _)

private theorem square_mass_add_of_orthogonal (p q : ℝ[X])
    (h : inner ℝ (M.evaluate p) (M.evaluate q)=0) :
    M.polynomialSquareMass (p+q)=M.polynomialSquareMass p+M.polynomialSquareMass q := by
  rw [M.square_mass_eq_inner,M.square_mass_eq_inner,M.square_mass_eq_inner]
  change inner ℝ (M.evaluation (p+q)) (M.evaluation (p+q))=_
  have h' : inner ℝ (M.evaluation q) (M.evaluation p)=0 := by rw [real_inner_comm]; exact h
  have H : inner ℝ (M.evaluation p) (M.evaluation q)=0 := h
  simp only [map_add,inner_add_left,inner_add_right,H,h',zero_add,add_zero]
  rfl

theorem christoffelMinimizer_degree {m : ℕ} (hm : 0<m) (y : ℝ) :
    (M.christoffelMinimizer m y).natDegree<m :=
  (natDegree_smul_le ..).trans_lt (M.christoffelPolynomial_degree m hm y)

theorem christoffelMinimizer_value {m : ℕ} (hm : 0<m) (y : ℝ) :
    (M.christoffelMinimizer m y).eval y=1 := by
  simp only [christoffelMinimizer,eval_smul,smul_eq_mul,christoffelValue]
  change (M.christoffelKernel m y y)⁻¹*(M.christoffelKernel m y y)=1
  exact inv_mul_cancel₀ (M.christoffelKernel_pos hm y).ne'

theorem christoffelMinimizer_norm {m : ℕ} (hm : 0<m) (hmN : m≤n+1) (y : ℝ) :
    M.polynomialSquareMass (M.christoffelMinimizer m y)=M.christoffelValue m y := by
  let K := M.christoffelPolynomial m y
  let u := K.eval y
  have hu : 0<u := M.christoffelKernel_pos hm y
  have hK : inner ℝ (M.evaluate K) (M.evaluate K)=u :=
    M.christoffel_reproducing hmN y K (M.christoffelPolynomial_degree m hm y)
  rw [M.square_mass_eq_inner]
  change inner ℝ (M.evaluation (u⁻¹ • K)) (M.evaluation (u⁻¹ • K))=u⁻¹
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right]
  change u⁻¹*(u⁻¹*inner ℝ (M.evaluate K) (M.evaluate K))=u⁻¹
  rw [hK,inv_mul_cancel₀ hu.ne',mul_one]

/-- The constrained minimizer and value for the finite measure. -/
theorem christoffel_minimizer {m : ℕ} (hm : 0<m) (hmN : m≤n+1) (y : ℝ) :
    IsLeast {s : ℝ | ∃ p : ℝ[X], p.natDegree<m ∧ p.eval y=1 ∧ s=M.polynomialSquareMass p}
      (M.christoffelValue m y) ∧
      (M.christoffelMinimizer m y).natDegree<m ∧
      (M.christoffelMinimizer m y).eval y=1 ∧
      M.polynomialSquareMass (M.christoffelMinimizer m y)=M.christoffelValue m y := by
  let R := M.christoffelMinimizer m y
  have hD := M.christoffelMinimizer_degree hm y
  have hY := M.christoffelMinimizer_value hm y
  have hN := M.christoffelMinimizer_norm hm hmN y
  refine ⟨⟨⟨R,hD,hY,hN.symm⟩,?_⟩,hD,hY,hN⟩
  rintro s ⟨p,hp,hy,rfl⟩
  let q := p-R
  have hq : q.natDegree<m := (natDegree_sub_le ..).trans_lt (max_lt hp hD)
  have hE : q.eval y=0 := by rw [show q=p-M.christoffelMinimizer m y from rfl,eval_sub,hy,hY,sub_self]
  have hK := M.christoffel_reproducing hmN y q hq
  have hO : inner ℝ (M.evaluate R) (M.evaluate q)=0 := by
    change inner ℝ (M.evaluation (M.christoffelValue m y • M.christoffelPolynomial m y)) _=_
    rw [map_smul,real_inner_smul_left]
    change M.christoffelValue m y*inner ℝ (M.evaluate (M.christoffelPolynomial m y)) (M.evaluate q)=0
    rw [hK,hE,mul_zero]
  have hP : p=R+q := by dsimp only [q]; abel
  conv_rhs => rw [hP]
  rw [M.square_mass_add_of_orthogonal R q hO]
  exact hN ▸ le_add_of_nonneg_right (M.square_mass_nonneg q)

/-- The minimum monic squared norm is the product of the squared couplings. -/
theorem monic_polynomial_minimum {m : ℕ} (hm : m<n+1) :
    IsLeast {s : ℝ | ∃ p : ℝ[X], IsMonicOfDegree p m ∧ s=M.polynomialSquareMass p}
      ((M.reconstructed.data.linkProduct m)^2) ∧
    IsMonicOfDegree (M.reconstructed.data.leading m) m ∧
    M.polynomialSquareMass (M.reconstructed.data.leading m)=(M.reconstructed.data.linkProduct m)^2 := by
  let J := M.reconstructed
  let i : Fin (n+1) := ⟨m,hm⟩
  let a := J.data.linkProduct m
  let P := J.data.leading m
  let Q := M.orthogonalPolynomial i
  have ha : 0<a := linkProduct_pos M.reconstructed_irreducible hm
  have hP : IsMonicOfDegree P m :=
    ⟨J.data.block_natDegree J.coupling_nonneg 0 m,J.data.block_monic J.coupling_nonneg 0 m⟩
  have hQ : normalizedLeading J m=Q := normalizedLeading_eq_orthogonalPolynomial M i
  have hEq : P=a • Q := by
    rw [←hQ,smul_eq_C_mul]
    change P=C a*(C a⁻¹*P)
    rw [←mul_assoc,←C_mul,mul_inv_cancel₀ ha.ne',C_1,one_mul]
  have hV : M.evaluation Q=M.polynomialBasis i := M.evaluate_orthogonalPolynomial i
  have hPnorm : M.polynomialSquareMass P=a^2 := by
    rw [M.square_mass_eq_inner]
    change inner ℝ (M.evaluation P) (M.evaluation P)=_
    rw [hEq,map_smul,hV,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,M.polynomialBasis.orthonormal.norm_eq_one,one_pow,mul_one,pow_two]
  refine ⟨⟨⟨P,hP,hPnorm.symm⟩,?_⟩,hP,hPnorm⟩
  rintro s ⟨p,hp,rfl⟩
  by_cases hz : m=0
  · have hp₀ : p=1 := isMonicOfDegree_zero_iff.mp (hz ▸ hp)
    have hP₀ : P=1 := isMonicOfDegree_zero_iff.mp (hz ▸ hP)
    rw [hp₀,←hP₀]
    exact hPnorm.ge
  let r := p-P
  have hr : r.natDegree<m := hp.natDegree_sub_lt hz hP
  have hOrtho : inner ℝ (M.evaluate P) (M.evaluate r)=0 := by
    change inner ℝ (M.evaluation P) (M.evaluation r)=_
    rw [hEq,map_smul,hV,real_inner_smul_left]
    have H : inner ℝ (M.polynomialBasis i) (M.evaluation r)=0 :=
      M.polynomialBasis_orthogonal_lower hr
    rw [H,mul_zero]
  have hAdd : p=P+r := by dsimp only [r]; abel
  conv_rhs => rw [hAdd]
  rw [M.square_mass_add_of_orthogonal P r hOrtho]
  exact hPnorm ▸ le_add_of_nonneg_right (M.square_mass_nonneg r)

/-- At full support size the monic characteristic polynomial has norm zero. -/
theorem monic_polynomial_minimum_le {m : ℕ} (hm : m≤n+1) :
    IsLeast {s : ℝ | ∃ p : ℝ[X], IsMonicOfDegree p m ∧ s=M.polynomialSquareMass p}
      ((M.reconstructed.data.linkProduct m)^2) ∧
    IsMonicOfDegree (M.reconstructed.data.leading m) m ∧
    M.polynomialSquareMass (M.reconstructed.data.leading m)=(M.reconstructed.data.linkProduct m)^2 := by
  rcases lt_or_eq_of_le hm with h | rfl
  · exact M.monic_polynomial_minimum h
  let J := M.reconstructed
  let P := J.data.leading (n+1)
  have hP : IsMonicOfDegree P (n+1) :=
    ⟨J.data.block_natDegree J.coupling_nonneg 0 (n+1),J.data.block_monic J.coupling_nonneg 0 (n+1)⟩
  have hChar : P=J.matrix.charpoly := J.data.block_eq_charpoly J.coupling_nonneg 0 (n+1)
  have hRoot (k : Fin (n+1)) : P.eval (M.node k)=0 := by
    rw [hChar,show J.matrix.charpoly=∏ i, (X-C (M.node i)) from M.reconstructed_charpoly,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp
  have hPnorm : M.polynomialSquareMass P=0 := by
    unfold polynomialSquareMass
    simp only [hRoot,zero_pow two_ne_zero,mul_zero,Finset.sum_const_zero]
  have hLink : J.data.linkProduct (n+1)=0 := by
    have h : J.data.aSq (n+1)=0 := by
      simp [J,reconstructed,Finite.fromMatrix]
    rw [Operators.JacobiData.linkProduct_succ,h,sqrt_zero,mul_zero]
  change IsLeast _ ((J.data.linkProduct (n+1))^2) ∧ _ ∧ _
  rw [hLink,zero_pow two_ne_zero]
  exact ⟨⟨⟨P,hP,hPnorm.symm⟩,by rintro s ⟨p,_,rfl⟩; exact M.square_mass_nonneg p⟩,hP,hPnorm⟩

end
end PersymmetricExtremals.Finite.DiscreteMeasure
