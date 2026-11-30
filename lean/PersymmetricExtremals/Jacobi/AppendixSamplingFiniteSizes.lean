import PersymmetricExtremals.Jacobi.AppendixGaussExactness
import PersymmetricExtremals.Jacobi.AppendixOrthogonalizationData

namespace PersymmetricExtremals

open Polynomial Real PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- At every fixed size, the comparison estimate follows from nodal interpolation. -/
theorem appendix_sampling_fixed_size {β : ℝ} (hβ : -1<β) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ f : ℝ[X], f.natDegree<n+1 →
      (∑ k : Fin (n+1), appendixPolynomialWeight hβ k*|f.eval ((shiftedNodes hβ n).value k)|^2)≤
        C*(∑ k : Fin (n+1), appendixRawWeight hβ k*|f.eval ((articleNodes β hβ (n+1)).value k)|^2) := by
  let S := articleNodes β hβ (n+1)
  let S₀ := shiftedNodes hβ n
  let w (k : Fin (n+1)) := appendixPolynomialWeight hβ k
  let W (k : Fin (n+1)) := appendixRawWeight hβ k
  let L := appendixNodalBasis S
  let N := (n:ℝ)+1
  let R (j k : Fin (n+1)) := N*w k*((L j).eval (S₀.value k))^2/(W j)
  let C := 1+∑ j, ∑ k, R j k
  have hW (j : Fin (n+1)) : 0<W j := appendix_raw_weight_pos hβ j
  have hw (k : Fin (n+1)) : 0<w k :=
    (Finite.spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).property.1 k
  have hN : 0<N := by dsimp only [N]; positivity
  have hR (j k : Fin (n+1)) : 0≤R j k :=
    div_nonneg (mul_nonneg (mul_nonneg hN.le (hw k).le) (sq_nonneg _)) (hW j).le
  have hC : 0<C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hR j k)
  refine ⟨C,hC,?_⟩
  intro f hf
  let M := appendixTargetMeasure hβ n
  let E (j : Fin (n+1)) := f.eval (S.value j)
  let Q := ∑ j : Fin (n+1), E j • L j
  have hQ : Q.natDegree≤n := by
    refine (natDegree_sum_le ..).trans (Finset.sup_le ?_)
    exact fun j _ => (natDegree_smul_le ..).trans (appendix_nodal_basis_degree S j)
  have hEval (j : Fin (n+1)) : Q.eval (S.value j)=E j := by
    dsimp only [Q,L]
    simp only [eval_finsetSum,eval_smul,smul_eq_mul,appendix_nodal_basis_eval]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl,mul_one]
    · exact fun k _ hk => by rw [ite_eq_right hk,mul_zero]
    · simp
  have hP : f=Q := M.evaluate_injective hf (Nat.lt_succ_of_le hQ) (by
    apply PiLp.ext
    intro j
    change sqrt (M.weight j)*f.eval (S.value j)=sqrt (M.weight j)*Q.eval (S.value j)
    rw [hEval])
  change (∑ k, w k*|f.eval (S₀.value k)|^2)≤C*(∑ j, W j*|E j|^2)
  simp_rw [sq_abs]
  have hE (k : Fin (n+1)) : f.eval (S₀.value k)=∑ j, E j*(L j).eval (S₀.value k) := by
    rw [hP]
    simp only [Q,eval_finsetSum,eval_smul,smul_eq_mul]
  have hPoint (k : Fin (n+1)) : (f.eval (S₀.value k))^2≤N*∑ j, (E j*(L j).eval (S₀.value k))^2 := by
    rw [hE]
    have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (n+1) => (1:ℝ))
      (fun j => E j*(L j).eval (S₀.value k))
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_succ,mul_one,N] using H
  calc
    _ ≤ ∑ k, w k*(N*∑ j, (E j*(L j).eval (S₀.value k))^2) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hPoint k) (hw k).le
    _ = ∑ k : Fin (n+1), ∑ j : Fin (n+1), R j k*(W j*(E j)^2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [R]
      field_simp [(hW j).ne']
    _ = ∑ j : Fin (n+1), (∑ k : Fin (n+1), R j k)*(W j*(E j)^2) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ ∑ j : Fin (n+1), C*(W j*(E j)^2) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hW j).le (sq_nonneg _))
      exact (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hR k l) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left zero_le_one)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Any eventual comparison at degree at most (N/2+1) extends to the printed range (N≥4). -/
theorem appendix_sampling_absorb_finite {β : ℝ} (hβ : -1<β)
    (a : ℝ) (ha : 0<a) (n₀ : ℕ)
    (h : ∀ n≥n₀, ∀ f : ℝ[X], f.natDegree≤(n+1)/2+1 →
      (∑ k : Fin (n+1), appendixPolynomialWeight hβ k*|f.eval ((shiftedNodes hβ n).value k)|^2)≤
        a*(∑ k : Fin (n+1), appendixRawWeight hβ k*|f.eval ((articleNodes β hβ (n+1)).value k)|^2)) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 4≤n+1 → ∀ f : ℝ[X], f.natDegree≤(n+1)/2+1 →
      (∑ k : Fin (n+1), appendixPolynomialWeight hβ k*|f.eval ((shiftedNodes hβ n).value k)|^2)≤
        C*(∑ k : Fin (n+1), appendixRawWeight hβ k*|f.eval ((articleNodes β hβ (n+1)).value k)|^2) := by
  choose c hc hC using appendix_sampling_fixed_size hβ
  let C := a+∑ j ∈ Finset.range n₀, c j
  have hS : 0≤∑ j ∈ Finset.range n₀, c j := Finset.sum_nonneg fun j _ => (hc j).le
  refine ⟨C,add_pos_of_pos_of_nonneg ha hS,?_⟩
  intro n hn f hf
  let R := ∑ k : Fin (n+1), appendixRawWeight hβ k*|f.eval ((articleNodes β hβ (n+1)).value k)|^2
  have hR : 0≤R := Finset.sum_nonneg fun k _ => mul_nonneg (appendix_raw_weight_pos hβ k).le (sq_nonneg _)
  by_cases hN : n₀≤n
  · exact (h n hN f hf).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS) hR)
  · have h₁ : c n≤C := (Finset.single_le_sum (fun j _ => (hc j).le)
      (Finset.mem_range.mpr (lt_of_not_ge hN))).trans (le_add_of_nonneg_left ha.le)
    have hD : f.natDegree<n+1 := by omega
    exact (hC n f hD).trans (mul_le_mul_of_nonneg_right h₁ hR)

end
end PersymmetricExtremals
