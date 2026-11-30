import PersymmetricExtremals.Finite.GroundNetwork

namespace PersymmetricExtremals.Finite

open Chains Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- Outgoing current, with the right boundary current set to zero. -/
def outgoing (j : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : i.val < n then j ⟨i.val, h⟩ else 0

/-- Incoming current, with the left boundary current set to zero. -/
def incoming (j : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : 0 < i.val then j ⟨i.val - 1, by omega⟩ else 0

theorem flow_point_evaluation (j : Fin n → ℝ) (g psi : Fin (n + 1) → ℝ)
    (i : Fin (n + 1))
    (h : ∀ k, g k + outgoing j k - incoming j k = if k = i then 1 else 0) :
    psi i = (∑ k, g k * psi k) + ∑ k : Fin n, j k * (psi k.castSucc - psi k.succ) := by
  classical
  have hsum : ∑ k, (g k + outgoing j k - incoming j k) * psi k = psi i := by
    simp_rw [h, ite_mul, one_mul, zero_mul]
    simp
  have hout : ∑ k, outgoing j k * psi k = ∑ k : Fin n, j k * psi k.castSucc := by
    rw [Fin.sum_univ_castSucc]
    simp [outgoing]
  have hin : ∑ k, incoming j k * psi k = ∑ k : Fin n, j k * psi k.succ := by
    rw [Fin.sum_univ_succ]
    simp [incoming]
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hout, hin] at hsum
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

private theorem weightedCS {ι : Type*} [Fintype ι] (w f a : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (∑ i, a i * f i)^2 ≤ (∑ i, w i * (f i)^2) * (∑ i, (a i)^2 / w i) := by
  classical
  have hr (i : ι) : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (hw i)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (w i) * f i) (fun i => a i / Real.sqrt (w i))
  have hmul (i : ι) : (Real.sqrt (w i) * f i) * (a i / Real.sqrt (w i)) = a i * f i := by
    field_simp [(hr i).ne']
  simp_rw [hmul, mul_pow, div_pow, Real.sq_sqrt (hw _).le] at h
  exact h

theorem network_thomson (J : Jacobi (n + 1)) (u : Fin (n + 1) → ℝ)
    (hu : J.matrix *ᵥ u = topEigenvalue J • u) (hupos : ∀ k, 0 < u k)
    (hedge : ∀ k, 0 < edgeConductance J u k) (hsp : ∀ x ∈ spectrum ℝ J.matrix, x < 1)
    (i : Fin (n + 1)) (j : Fin n → ℝ) (g : Fin (n + 1) → ℝ)
    (hdiv : ∀ k, g k + outgoing j k - incoming j k = if k = i then 1 else 0) :
    J.green i i / (u i)^2 ≤
      (∑ k : Fin n, (j k)^2 / edgeConductance J u k) +
        ∑ k, (g k)^2 / groundConductance J u k := by
  have hQ := groundForm_variational J hsp u hupos i
  obtain ⟨psi, hpsi, hro⟩ := hQ.1
  have hA : (1 - J.matrix).PosDef := by
    have h := J.affine_posDef 1 (-1) (fun x hx => by linarith [hsp x hx])
    simpa [Matrix.scalar, sub_eq_add_neg] using h
  have hvec : (fun k => u k * psi k) ≠ 0 := by
    intro hh
    apply hpsi
    funext k
    have he : u k * psi k = 0 := congrFun hh k
    exact (mul_eq_zero.mp he).resolve_left (hupos k).ne'
  have hpos : 0 < groundForm J u psi := by
    simpa [groundForm, quadratic] using hA.dotProduct_mulVec_pos hvec
  have hpenalty (k : Fin (n + 1)) : 0 < groundConductance J u k :=
    mul_pos (sub_pos.mpr (hsp _ (topEigenvalue_max J).1)) (sq_pos_of_pos (hupos k))
  let w : Fin (n + 1) ⊕ Fin n → ℝ :=
    Sum.elim (groundConductance J u) (edgeConductance J u)
  let f : Fin (n + 1) ⊕ Fin n → ℝ :=
    Sum.elim psi (fun k => psi k.castSucc - psi k.succ)
  have hw (k : Fin (n + 1) ⊕ Fin n) : 0 < w k := by
    cases k with
    | inl k => exact hpenalty k
    | inr k => exact hedge k
  have hcs := weightedCS w f (Sum.elim g j) hw
  simp only [Fintype.sum_sum_type, f, w, Sum.elim_inl, Sum.elim_inr] at hcs
  have hsgn (k : Fin n) : (psi k.castSucc - psi k.succ)^2 = (psi k.succ - psi k.castSucc)^2 := by ring
  simp_rw [hsgn] at hcs
  rw [← flow_point_evaluation j g psi i hdiv] at hcs
  change (psi i)^2 ≤ networkQuadratic J u psi * _ at hcs
  rw [hro]
  apply (div_le_iff₀ hpos).mpr
  rw [groundForm_eq_network J u psi hu]
  simpa only [add_comm, mul_comm] using hcs

end
end PersymmetricExtremals.Finite
