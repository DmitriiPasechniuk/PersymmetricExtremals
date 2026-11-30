import PersymmetricExtremals.Finite.GroundForm

namespace PersymmetricExtremals.Finite

open Chains Operators Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ} (J : Jacobi (n + 1))

/-- Vertex conductances to ground. -/
def groundConductance (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (1 - topEigenvalue J) * u i ^ 2

/-- Conductances between successive vertices. -/
def edgeConductance (u : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  J.matrix i.castSucc i.succ * u i.castSucc * u i.succ

/-- The printed form in Lemma A.2. -/
def networkQuadratic (u psi : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, groundConductance J u i * psi i ^ 2) +
    ∑ i : Fin n, edgeConductance J u i * (psi i.succ - psi i.castSucc)^2

theorem groundForm_eq_network (u psi : Fin (n + 1) → ℝ)
    (hu : J.matrix *ᵥ u = topEigenvalue J • u) :
    groundForm J u psi = networkQuadratic J u psi := by
  let W (i j : Fin (n + 1)) := J.matrix i j * u i * u j
  let L (i j : Fin (n + 1)) := W i j * (psi j - psi i)^2
  let S := ∑ i : Fin (n + 1), (u i * psi i)^2
  let T := ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), W i j * (psi i * psi j)
  have hs (i j : Fin (n + 1)) : W i j = W j i := by
    have hm : J.matrix i j = J.matrix j i := by
      simpa using (congr_fun (congr_fun J.matrix_isHermitian.eq i) j).symm
    unfold W
    rw [hm]
    ring
  have ht (i j : Fin (n + 1)) : L i j = L j i := by
    unfold L
    rw [hs i j]
    ring
  have hr (i : Fin (n + 1)) : ∑ j, J.matrix i j * u j = topEigenvalue J * u i := by
    simpa only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hu i
  have hw (i : Fin (n + 1)) : ∑ j, W i j = topEigenvalue J * (u i)^2 := by
    calc
      _ = (u i) * (∑ j, J.matrix i j * u j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        unfold W
        ring
      _ = _ := by rw [hr]; ring
  have h₁ : ∑ i, ∑ j, W i j * (psi i)^2 = topEigenvalue J * S := by
    simp_rw [← Finset.sum_mul, hw]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h₂ : ∑ i, ∑ j, W i j * (psi j)^2 = topEigenvalue J * S := by
    rw [Finset.sum_comm]
    simpa only [hs] using h₁
  have he : ∑ i, ∑ j, L i j = 2 * (topEigenvalue J * S - T) := by
    have h (i j : Fin (n + 1)) : L i j =
        W i j * (psi i)^2 + W i j * (psi j)^2 - 2 * (W i j * (psi i * psi j)) := by
      unfold L
      ring
    simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂]
    change _ - 2 * T = _
    ring
  have hd (i j : Fin (n + 1)) : L i j =
      (if i.val + 1 = j.val then L i j else 0) +
      (if j.val + 1 = i.val then L i j else 0) := by
    by_cases hij : i = j
    · subst j
      simp [L]
    by_cases h₁ : i.val + 1 = j.val
    · simp [h₁, show ¬j.val + 1 = i.val by omega]
    by_cases h₂ : j.val + 1 = i.val
    · simp [h₁, h₂]
    have hzero : J.matrix i j = 0 := by
      simp [Jacobi.matrix, JacobiData.matrix_apply, hij, h₁, h₂]
    simp [h₁, h₂, L, W, hzero]
  have hupp : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (if i.val + 1 = j.val then L i j else 0) =
        ∑ i : Fin n, L i.castSucc i.succ := by
    rw [Fin.sum_univ_castSucc]
    have hlast (j : Fin (n + 1)) : ¬(Fin.last n).val + 1 = j.val := by
      simp only [Fin.val_last]
      omega
    simp_rw [ite_eq_right (hlast _), Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have hj (j : Fin (n + 1)) : i.castSucc.val + 1 = j.val ↔ j = i.succ := by
      rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, eq_comm]
    simp_rw [hj]
    simp
  have hlow : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (if j.val + 1 = i.val then L i j else 0) = ∑ i : Fin n, L i.castSucc i.succ := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ i, ∑ j, (if i.val + 1 = j.val then L i j else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [ht j i]
      _ = _ := hupp
  have hlinks : 2 * (∑ i : Fin n, L i.castSucc i.succ) = ∑ i, ∑ j, L i j := by
    symm
    calc
      _ = ∑ i, ∑ j, ((if i.val + 1 = j.val then L i j else 0) +
          (if j.val + 1 = i.val then L i j else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hd i j
      _ = _ := by simp only [Finset.sum_add_distrib, hupp, hlow]; ring
  have hq : groundForm J u psi = S - T := by
    simp only [groundForm, quadratic, sub_mulVec, one_mulVec, dotProduct_sub]
    congr 1
    · simp only [S, dotProduct, pow_two]
    · simp only [T, dotProduct, mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold W
      ring
  have hg : (∑ i, groundConductance J u i * psi i ^ 2) = (1 - topEigenvalue J) * S := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold groundConductance
    ring
  change groundForm J u psi =
    (∑ i, groundConductance J u i * psi i ^ 2) + ∑ i : Fin n, L i.castSucc i.succ
  rw [hq, hg]
  linarith only [hlinks, he]

theorem groundForm_without_leakage (u psi : Fin (n + 1) → ℝ)
    (hu : J.matrix *ᵥ u = topEigenvalue J • u) :
    let v := fun k => u k * psi k
    v ⬝ᵥ ((topEigenvalue J • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - J.matrix) *ᵥ v) =
      ∑ k : Fin n, edgeConductance J u k * (psi k.succ - psi k.castSucc)^2 := by
  let v := fun k => u k * psi k
  have h := groundForm_eq_network J u psi hu
  have hleak : (∑ k, groundConductance J u k * (psi k)^2) =
      (1 - topEigenvalue J) * (v ⬝ᵥ v) := by
    rw [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold groundConductance v
    ring
  rw [networkQuadratic, hleak] at h
  change v ⬝ᵥ ((1 - J.matrix) *ᵥ v) = _ at h
  simp only [sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h ⊢
  linarith

end
end PersymmetricExtremals.Finite
