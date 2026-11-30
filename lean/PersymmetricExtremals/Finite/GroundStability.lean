import PersymmetricExtremals.Finite.GroundNetwork

namespace PersymmetricExtremals.Finite

open Chains Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ}

theorem networkQuadratic_pos (J : Jacobi (n + 1)) (u : Fin (n + 1) → ℝ)
    (hsp : ∀ x ∈ spectrum ℝ J.matrix, x < 1) (hpos : ∀ k, 0 < u k)
    (hu : J.matrix *ᵥ u = topEigenvalue J • u)
    {psi : Fin (n + 1) → ℝ} (hpsi : psi ≠ 0) :
    0 < networkQuadratic J u psi := by
  have hA : (1 - J.matrix).PosDef := by
    have h := J.affine_posDef 1 (-1) (fun x hx => by linarith [hsp x hx])
    simpa [Matrix.scalar, sub_eq_add_neg] using h
  have hv : (fun j => u j * psi j) ≠ 0 := by
    intro he
    apply hpsi
    funext j
    have hj : u j * psi j = 0 := congrFun he j
    exact (mul_eq_zero.mp hj).resolve_left (hpos j).ne'
  rw [← groundForm_eq_network J u psi hu]
  simpa [groundForm, quadratic] using hA.dotProduct_mulVec_pos hv

theorem networkQuadratic_compare (J J' : Jacobi (n + 1)) (u u' psi : Fin (n + 1) → ℝ)
    (ε : ℝ) (hgpos : ∀ k, 0 < groundConductance J u k)
    (hcpos : ∀ k, 0 < edgeConductance J u k)
    (hg : ∀ k, groundConductance J' u' k / groundConductance J u k ∈ Set.Icc (1-ε) (1+ε))
    (hc : ∀ k, edgeConductance J' u' k / edgeConductance J u k ∈ Set.Icc (1-ε) (1+ε)) :
    (1 - ε) * networkQuadratic J u psi ≤ networkQuadratic J' u' psi ∧
    networkQuadratic J' u' psi ≤ (1 + ε) * networkQuadratic J u psi := by
  have hglo (k : Fin (n + 1)) := (le_div_iff₀ (hgpos k)).mp (hg k).1
  have hghi (k : Fin (n + 1)) := (div_le_iff₀ (hgpos k)).mp (hg k).2
  have hclo (k : Fin n) := (le_div_iff₀ (hcpos k)).mp (hc k).1
  have hchi (k : Fin n) := (div_le_iff₀ (hcpos k)).mp (hc k).2
  simp only [networkQuadratic, mul_add, Finset.mul_sum, ← mul_assoc]
  constructor <;> apply add_le_add <;> apply Finset.sum_le_sum <;> intro k _ <;>
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  · exact hglo k
  · exact hclo k
  · exact hghi k
  · exact hchi k

private theorem compare_max_ratio {ι : Type*} (f A B : ι → ℝ) (a b r s : ℝ)
    (ha : 0 < a) (hA : ∀ x, 0 < A x) (hB : ∀ x, 0 < B x)
    (hf : ∀ x, 0 ≤ f x) (hAB : ∀ x, a * A x ≤ B x ∧ B x ≤ b * A x)
    (hr : IsGreatest (Set.range fun x => f x / A x) r)
    (hs : IsGreatest (Set.range fun x => f x / B x) s) :
    r / b ≤ s ∧ s ≤ r / a := by
  obtain ⟨x, hx⟩ := hr.1
  obtain ⟨y, hy⟩ := hs.1
  constructor
  · calc
      r / b = f x / (b * A x) := by rw [← hx, div_div, mul_comm (A x)]
      _ ≤ f x / B x := div_le_div_of_nonneg_left (hf x) (hB x) (hAB x).2
      _ ≤ s := hs.2 ⟨x, rfl⟩
  · calc
      s = f y / B y := hy.symm
      _ ≤ f y / (a * A y) := div_le_div_of_nonneg_left (hf y) (mul_pos ha (hA y)) (hAB y).1
      _ = (f y / A y) / a := by rw [div_div, mul_comm (A y)]
      _ ≤ r / a := div_le_div_of_nonneg_right (hr.2 ⟨y, rfl⟩) ha.le

/-- Quantitative comparison under relative perturbations of the two sets of conductances. -/
theorem network_relative_stability (J J' : Jacobi (n + 1))
    (u u' : Fin (n + 1) → ℝ)
    (hsp : ∀ x ∈ spectrum ℝ J.matrix, x < 1)
    (hsp' : ∀ x ∈ spectrum ℝ J'.matrix, x < 1)
    (hu : J.matrix *ᵥ u = topEigenvalue J • u) (hu' : J'.matrix *ᵥ u' = topEigenvalue J' • u')
    (hpos : ∀ k, 0 < u k) (hpos' : ∀ k, 0 < u' k) (i : Fin (n + 1)) (ε : ℝ)
    (hε : 0 ≤ ε) (hε' : ε < 1)
    (hg : ∀ k, groundConductance J' u' k / groundConductance J u k ∈ Set.Icc (1-ε) (1+ε))
    (he : ∀ k, 0 < edgeConductance J u k)
    (hc : ∀ k, edgeConductance J' u' k / edgeConductance J u k ∈ Set.Icc (1-ε) (1+ε))
    (hi : (u' i)^2 / (u i)^2 ∈ Set.Icc (1-ε) (1+ε)) :
    |J'.green i i / J.green i i - 1| ≤ 2 * ε / (1 - ε) := by
  let V := {psi : Fin (n + 1) → ℝ // psi ≠ 0}
  let Q := fun x : V => networkQuadratic J u x.val
  let Q' := fun x : V => networkQuadratic J' u' x.val
  let r := J.green i i / (u i)^2
  let s := J'.green i i / (u' i)^2
  have ha : 0 < 1 - ε := sub_pos.mpr hε'
  have hb : 0 < 1 + ε := by linarith
  have hgpos (k : Fin (n + 1)) : 0 < groundConductance J u k :=
    mul_pos (sub_pos.mpr (hsp _ (topEigenvalue_max J).1)) (sq_pos_of_pos (hpos k))
  have hscale (x : V) : (1 - ε) * Q x ≤ Q' x ∧ Q' x ≤ (1 + ε) * Q x := by
    exact networkQuadratic_compare J J' u u' x.val ε hgpos he hg hc
  have hr : IsGreatest (Set.range fun x : V => (x.val i)^2 / Q x) r := by
    convert groundForm_variational J hsp u hpos i using 1
    ext v
    change (∃ x : V, (x.val i)^2 / Q x = v) ↔
      ∃ psi, psi ≠ 0 ∧ v = (psi i)^2 / groundForm J u psi
    simp only [Q, groundForm_eq_network J u _ hu]
    exact ⟨fun ⟨x, h⟩ => ⟨x.val, x.property, h.symm⟩,
      fun ⟨x, h, hx⟩ => ⟨⟨x, h⟩, hx.symm⟩⟩
  have hs : IsGreatest (Set.range fun x : V => (x.val i)^2 / Q' x) s := by
    convert groundForm_variational J' hsp' u' hpos' i using 1
    ext v
    change (∃ x : V, (x.val i)^2 / Q' x = v) ↔
      ∃ psi, psi ≠ 0 ∧ v = (psi i)^2 / groundForm J' u' psi
    simp only [Q', groundForm_eq_network J' u' _ hu']
    exact ⟨fun ⟨x, h⟩ => ⟨x.val, x.property, h.symm⟩,
      fun ⟨x, h, hx⟩ => ⟨⟨x, h⟩, hx.symm⟩⟩
  have hh := compare_max_ratio (fun x : V => (x.val i)^2) Q Q' (1-ε) (1+ε) r s ha
    (fun x => networkQuadratic_pos J u hsp hpos hu x.property)
    (fun x => networkQuadratic_pos J' u' hsp' hpos' hu' x.property)
    (fun _ => sq_nonneg _) hscale hr hs
  have hG : 0 < J.green i i := by
    have h := J.affine_posDef 1 (-1) (fun x hx => by linarith [hsp x hx])
    have h' : (1 - J.matrix).PosDef := by simpa [Matrix.scalar, sub_eq_add_neg] using h
    exact h'.inv.diag_pos
  have hrpos : 0 < r := div_pos hG (sq_pos_of_pos (hpos i))
  have hfactor : J'.green i i / J.green i i = ((u' i)^2 / (u i)^2) * (s / r) := by
    dsimp [r, s]
    field_simp [hG.ne', (hpos i).ne', (hpos' i).ne']
  have hlow : (1 - ε) / (1 + ε) ≤ J'.green i i / J.green i i := by
    rw [hfactor, show (1 - ε) / (1 + ε) = (1 - ε) * (1 / (1 + ε)) by ring]
    apply mul_le_mul hi.1 ?_ (by positivity) (ha.le.trans hi.1)
    apply (le_div_iff₀ hrpos).mpr
    simpa only [one_div_mul_eq_div] using hh.1
  have hhigh : J'.green i i / J.green i i ≤ (1 + ε) / (1 - ε) := by
    rw [hfactor, show (1 + ε) / (1 - ε) = (1 + ε) * (1 / (1 - ε)) by ring]
    apply mul_le_mul hi.2 ?_ ?_ hb.le
    · apply (div_le_iff₀ hrpos).mpr
      simpa only [one_div_mul_eq_div, mul_comm r] using hh.2
    · have h := (div_pos hrpos hb).le.trans hh.1
      exact div_nonneg h hrpos.le
  apply abs_le.mpr
  constructor
  · have hden : 2 * ε / (1 + ε) ≤ 2 * ε / (1 - ε) :=
      div_le_div_of_nonneg_left (by positivity) ha (by linarith)
    have ht : (1 - ε) / (1 + ε) - 1 = -(2 * ε / (1 + ε)) := by
      field_simp [hb.ne']
      ring
    linarith
  · have ht : (1 + ε) / (1 - ε) - 1 = 2 * ε / (1 - ε) := by
      field_simp [ha.ne']
      ring
    linarith

end
end PersymmetricExtremals.Finite
