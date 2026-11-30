import PersymmetricExtremals.Jacobi.AppendixCouplingNormComparison
import PersymmetricExtremals.Jacobi.AppendixOrthogonalizationUniform
import PersymmetricExtremals.Jacobi.AppendixWeightUniformDetails

namespace PersymmetricExtremals

open Real Polynomial Set PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The monic variational minimum, expressed through the recurrence links. -/
def appendixMonicMinimum {n : ℕ} (M : DiscreteMeasure (n+1)) (m : ℕ) : ℝ :=
  (M.reconstructed.data.linkProduct m)^2

private theorem appendix_monic_minimum_pos {n : ℕ} (M : DiscreteMeasure (n+1)) (i : Fin (n+1)) :
    0<appendixMonicMinimum M i.val :=
  sq_pos_of_pos (Finite.linkProduct_pos M.reconstructed_irreducible i.isLt)

private theorem appendix_orthogonal_square_mass {n : ℕ} (M : DiscreteMeasure (n+1)) (i : Fin (n+1)) :
    M.polynomialSquareMass (M.orthogonalPolynomial i)=1 := by
  rw [M.square_mass_eq_inner]
  change inner ℝ (M.evaluation (M.orthogonalPolynomial i)) (M.evaluation (M.orthogonalPolynomial i))=1
  rw [show M.evaluation (M.orthogonalPolynomial i)=M.polynomialBasis i from M.evaluate_orthogonalPolynomial i,
    real_inner_self_eq_norm_sq, M.polynomialBasis.orthonormal.norm_eq_one, one_pow]

private theorem appendix_monic_orthogonal_trial {n : ℕ} (M M' : DiscreteMeasure (n+1)) (i : Fin (n+1)) :
    let a := M.reconstructed.data.linkProduct i.val
    let p := M.orthogonalPolynomial i
    IsMonicOfDegree (a • p) i.val ∧
      appendixMonicMinimum M' i.val≤appendixMonicMinimum M i.val*M'.polynomialSquareMass p := by
  let a := M.reconstructed.data.linkProduct i.val
  let p := M.orthogonalPolynomial i
  let P := M.reconstructed.data.leading i.val
  have ha : 0<a := Finite.linkProduct_pos M.reconstructed_irreducible i.isLt
  have hp : normalizedLeading M.reconstructed i.val=p := normalizedLeading_eq_orthogonalPolynomial M i
  have hEq : P=a • p := by
    rw [←hp,smul_eq_C_mul]
    change P=C a*(C a⁻¹*P)
    rw [←mul_assoc,←C_mul,mul_inv_cancel₀ ha.ne',C_1,one_mul]
  have hP := (M.monic_polynomial_minimum i.isLt).2.1
  change IsMonicOfDegree P i.val at hP
  refine ⟨hEq ▸ hP,?_⟩
  have hMass : M'.polynomialSquareMass (a • p)=a^2*M'.polynomialSquareMass p := by
    change (∑ k, M'.weight k*((a • p).eval (M'.node k))^2)=a^2*(∑ k, M'.weight k*(p.eval (M'.node k))^2)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [eval_smul,smul_eq_mul]; ring
  exact (M'.monic_polynomial_minimum i.isLt).1.2 ⟨a • p,hEq ▸ hP,hMass.symm⟩

/-- The two monic comparisons and the pointwise norm errors in the proof of A.15. -/
theorem appendix_coupling_monic_comparison {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1), i.val≤(n+1)/2+1 →
      let N := (n:ℝ)+1
      let M₀ := shiftedModelMeasure hβ n
      let M := appendixTargetMeasure hβ n
      let Z₀ := appendixMonicMinimum M₀ i.val
      let Z := appendixMonicMinimum M i.val
      let a₀ := M₀.reconstructed.data.linkProduct i.val
      let a := M.reconstructed.data.linkProduct i.val
      let p₀ := shiftedModelPolynomial hβ n i
      let p := M.orthogonalPolynomial i
      let c := (appendixRawMass hβ n)⁻¹
      let e := appendixCouplingSquareMassError hβ (n := n)
      IsMonicOfDegree (a₀ • p₀) i.val ∧ IsMonicOfDegree (a • p) i.val ∧
      Z≤Z₀*M.polynomialSquareMass p₀ ∧ Z₀≤Z*M₀.polynomialSquareMass p ∧
      M.polynomialSquareMass p₀=c*(1+∑ k : Fin (n+1), e p₀ k) ∧
      |M.polynomialSquareMass p₀/c-1|≤C/N ∧
      (∀ k : Fin (n+1), |e p₀ k|≤C*appendixWeightRate (appendixPairEdgeIndex k)/N ∧
        |e p k|≤C*appendixWeightRate (appendixPairEdgeIndex k)/N) ∧
      Z≤c*Z₀*(1+C/N) ∧ c*Z₀≤Z*(1+C/N) := by
  obtain ⟨A,hA,hOrth⟩ := appendix_orthogonalization_uniform hβ
  obtain ⟨B,hB,hNorm⟩ := appendix_polynomial_norm_comparison_from_segments hβ A hA
  obtain ⟨D,_,hInv⟩ := appendix_weight_normalizer_bound hβ
  let C := B*(1+exp D)
  have hC : 0<C := by dsimp only [C]; positivity
  have hB' : B≤C := le_mul_of_one_le_right hB.le (le_add_of_nonneg_right (exp_pos D).le)
  have hBD : B*exp D≤C := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hB.le
  refine ⟨C,hC,?_⟩
  intro n i hi
  let N := (n:ℝ)+1
  let M₀ := shiftedModelMeasure hβ n
  let M := appendixTargetMeasure hβ n
  let Z₀ := appendixMonicMinimum M₀ i.val
  let Z := appendixMonicMinimum M i.val
  let p₀ := shiftedModelPolynomial hβ n i
  let p := M.orthogonalPolynomial i
  let W := appendixRawMass hβ n
  let c := W⁻¹
  let e := appendixCouplingSquareMassError hβ (n := n)
  have hN : 0<N := by dsimp only [N]; positivity
  have hW : 0<W := appendix_raw_mass_pos hβ n
  have hc : 0<c := inv_pos_of_pos hW
  have hCW : c*W=1 := inv_mul_cancel₀ hW.ne'
  have hcD : c≤exp D := (hInv n).2.1
  have hZ₀ : 0<Z₀ := appendix_monic_minimum_pos M₀ i
  have hZ : 0<Z := appendix_monic_minimum_pos M i
  have hMass₀ : M₀.polynomialSquareMass p₀=1 := appendix_orthogonal_square_mass M₀ i
  have hMass : M.polynomialSquareMass p=1 := appendix_orthogonal_square_mass M i
  have hSeg := ((hOrth n).2 i hi).2.1.2
  have hSeg₀ (k : Fin (n+1)) (x : ℝ) (hx : x∈uIcc (M₀.node k) (M.node k)) :
      let s := sqrt (N*appendixPolynomialWeight hβ k)
      s*|p₀.eval x|≤A ∧ s*|p₀.derivative.eval x|≤A*N^2/(appendixPairEdgeIndex k:ℝ) := by
    dsimp only
    obtain ⟨hV,hD'⟩ := hSeg k x hx
    exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (p.eval x)))
      (sqrt_nonneg _)).trans hV,
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (p.derivative.eval x)))
        (sqrt_nonneg _)).trans hD'⟩
  have hSeg₁ (k : Fin (n+1)) (x : ℝ) (hx : x∈uIcc (M₀.node k) (M.node k)) :
      let s := sqrt (N*appendixPolynomialWeight hβ k)
      s*|p.eval x|≤A ∧ s*|p.derivative.eval x|≤A*N^2/(appendixPairEdgeIndex k:ℝ) := by
    dsimp only
    obtain ⟨hV,hD'⟩ := hSeg k x hx
    exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg (p₀.eval x)))
      (sqrt_nonneg _)).trans hV,
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg (p₀.derivative.eval x)))
        (sqrt_nonneg _)).trans hD'⟩
  obtain ⟨hEq,hTerms₀,hErr₀⟩ := hNorm n p₀ hSeg₀
  obtain ⟨_,hTerms,hErr⟩ := hNorm n p hSeg₁
  have hExact : M.polynomialSquareMass p₀=c*(1+∑ k : Fin (n+1), e p₀ k) := by
    rw [←hMass₀,←hEq,←mul_assoc,hCW,one_mul]
  have hRel : |M.polynomialSquareMass p₀/c-1|≤C/N := by
    rw [div_eq_mul_inv,show c⁻¹=W from inv_inv W,mul_comm,←hMass₀]
    exact hErr₀.trans (div_le_div_of_nonneg_right hB' hN.le)
  have hUp : M.polynomialSquareMass p₀≤c*(1+C/N) := by
    have H := (le_abs_self _).trans hRel
    have H' : M.polynomialSquareMass p₀/c≤1+C/N := by linarith only [H]
    exact (div_le_iff₀ hc).mp H' |>.trans_eq (mul_comm _ _)
  have hBack : c*M₀.polynomialSquareMass p≤1+C/N := by
    have H : |W-M₀.polynomialSquareMass p|≤B/N := by
      change |W*M.polynomialSquareMass p-M₀.polynomialSquareMass p|≤B/N at hErr
      rwa [hMass,mul_one] at hErr
    have H' := (neg_le_abs (W-M₀.polynomialSquareMass p)).trans H
    have H'' : M₀.polynomialSquareMass p≤W+B/N := by linarith only [H']
    calc
      _ ≤ c*(W+B/N) := mul_le_mul_of_nonneg_left H'' hc.le
      _ = 1+B*c/N := by rw [mul_add,hCW]; ring
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hcD hB.le).trans hBD) hN.le)
  obtain ⟨hP₀,hTrial₀⟩ := appendix_monic_orthogonal_trial M₀ M i
  obtain ⟨hP,hTrial⟩ := appendix_monic_orthogonal_trial M M₀ i
  refine ⟨hP₀,hP,hTrial₀,hTrial,hExact,hRel,?_,?_,?_⟩
  · intro k
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB'
      (appendixWeightRate_nonneg (appendixPairEdgeIndex k))) hN.le
    exact ⟨(hTerms₀ k).trans h,(hTerms k).trans h⟩
  · exact hTrial₀.trans ((mul_le_mul_of_nonneg_left hUp hZ₀.le).trans_eq (by ring))
  · exact (mul_le_mul_of_nonneg_left hTrial hc.le).trans
      ((mul_le_mul_of_nonneg_left hBack hZ.le).trans_eq' (by ring))

end
end PersymmetricExtremals
