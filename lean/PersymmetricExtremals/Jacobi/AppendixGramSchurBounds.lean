import PersymmetricExtremals.Jacobi.AppendixOrthogonalizationData

namespace PersymmetricExtremals

open Matrix Real
noncomputable section

variable {β : ℝ} (hβ : -1<β) {n : ℕ}

/-- The quantitative estimates for the inverse Gram row and Schur complement
follow from the lower Gram bound and entrywise error for the same block. -/
theorem appendix_gram_schur_bounds (i : Fin (n+1)) {B d : ℝ} (hB : 0<B) (hd : 0<d)
    (hDiag : |appendixGramError hβ i i|≤B/((n:ℝ)+1))
    (hEntries : ∀ j : Fin i.val, |appendixGramRow hβ i j|≤B/((n:ℝ)+1))
    (hLower : ∀ x : Fin i.val → ℝ,
      d*(∑ j, (x j)^2)≤ x ⬝ᵥ (appendixGramBlock hβ i *ᵥ x)) :
    (∑ j : Fin i.val, |appendixProjectionRow hβ i j|)≤B/d ∧
      |appendixGramSigma hβ i-1|≤B*(1+B/d)/((n:ℝ)+1) := by
  let N := (n:ℝ)+1
  let M := appendixGramBlock hβ i
  let q := appendixGramRow hβ i
  let p := appendixProjectionRow hβ i
  let S := ∑ j, |p j|
  let Q := ∑ j, (p j)^2
  have hN : 0<N := by dsimp only [N]; positivity
  have hS : 0≤S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (appendix_gram_block_posDef hβ i).isUnit
  have hProject : p ᵥ* M=q := by
    change (q ᵥ* M⁻¹) ᵥ* M=q
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ hM,Matrix.vecMul_one]
  have hEnergy : d*Q≤∑ j, q j*p j := by
    have H : d*Q≤p ⬝ᵥ (M *ᵥ p) := hLower p
    rw [Matrix.dotProduct_mulVec,hProject] at H
    exact H
  have hPair : |∑ j, p j*q j|≤(B/N)*S := by
    calc
      _ ≤ ∑ j, |p j*q j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (B/N)*|p j| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul,mul_comm (|p j|)]
        exact mul_le_mul_of_nonneg_right (hEntries j) (abs_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hQ : d*Q≤(B/N)*S := by
    refine hEnergy.trans ((le_abs_self _).trans ?_)
    simpa only [mul_comm (q _)] using hPair
  have hC : S^2≤(i.val:ℝ)*Q := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin i.val => (1:ℝ)) (fun j => |p j|)
    simpa only [one_mul,one_pow,sq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,S,Q] using H
  have hi : (i.val:ℝ)≤N := by
    have H : ((i.val:ℕ):ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast i.isLt.le
    simpa only [N,Nat.cast_succ] using H
  have hAll : d*S^2≤B*S := by
    calc
      _ ≤ d*((i.val:ℝ)*Q) := mul_le_mul_of_nonneg_left hC hd.le
      _ = (i.val:ℝ)*(d*Q) := by ring
      _ ≤ (i.val:ℝ)*((B/N)*S) := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg _)
      _ ≤ N*((B/N)*S) := mul_le_mul_of_nonneg_right hi (by positivity)
      _ = _ := by field_simp [hN.ne']
  have hL : S≤B/d := by
    by_cases he : S=0
    · rw [he]
      exact (div_pos hB hd).le
    have hs : 0<S := lt_of_le_of_ne hS (Ne.symm he)
    apply (le_div_iff₀ hd).mpr
    apply (mul_le_mul_iff_right₀ hs).mp
    linarith only [hAll,show S*d*S=d*S^2 by ring]
  refine ⟨hL,?_⟩
  change |(1+appendixGramError hβ i i-p ⬝ᵥ q)-1|≤B*(1+B/d)/N
  rw [show (1+appendixGramError hβ i i-p ⬝ᵥ q)-1=appendixGramError hβ i i-(p ⬝ᵥ q) by ring]
  calc
    _ ≤ |appendixGramError hβ i i|+|p ⬝ᵥ q| := abs_sub _ _
    _ ≤ B/N+(B/N)*S := add_le_add hDiag hPair
    _ ≤ B/N+(B/N)*(B/d) := add_le_add_right (mul_le_mul_of_nonneg_left hL (div_nonneg hB.le hN.le)) _
    _ = _ := by ring

end
end PersymmetricExtremals
