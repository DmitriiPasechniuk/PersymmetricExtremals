import PersymmetricExtremals.Chains.StringMeasure.StringQuantileAtoms

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState Packing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

variable {n : ℕ} {J : Chains.Jacobi n} {gap : ℝ}

/-- The packed step density is positive exactly on the union of its closed cells. -/
theorem packedDensity_pos_iff (P : Representation J.green gap) (hn : 0 < n) (x : ℝ) :
    0 < (packedDensity P hn).value x ↔ ∃ i, x ∈ Icc (P.left i) (P.right i) := by
  rw [packedDensity_formula]
  constructor
  · intro h
    by_contra hno
    simp only [not_exists] at hno
    have h0 : ∑ i : Fin n, (Icc (P.left i) (P.right i)).indicator
        (fun _ => (J.green i i/(n:ℝ))^2) x = 0 :=
      Finset.sum_eq_zero fun i _ => indicator_of_notMem (hno i) _
    rw [h0] at h
    exact lt_irrefl 0 h
  · rintro ⟨i, hi⟩
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    refine Finset.sum_pos' (fun j _ => indicator_nonneg (fun _ _ => sq_nonneg _) _)
      ⟨i, Finset.mem_univ _, ?_⟩
    rw [indicator_of_mem hi]
    exact pow_pos (div_pos (P.diagonal_pos i) hn') 2

theorem packedDensity_cells_lt (P : Representation J.green gap) (i : Fin n) :
    P.left i < P.right i := by
  have h := P.length i
  have hpos := one_div_pos.mpr (P.diagonal_pos i)
  linarith only [h, hpos]

theorem packedDensity_compactSupport (P : Representation J.green gap) (hn : 0 < n) :
    HasCompactSupport (packedDensity P hn).value := by
  refine HasCompactSupport.intro (isCompact_iUnion fun i => isCompact_Icc (a := P.left i)
    (b := P.right i)) fun x hx => ?_
  have hnot : ¬ 0 < (packedDensity P hn).value x := fun h =>
    hx (mem_iUnion.mpr ((packedDensity_pos_iff P hn x).mp h))
  exact le_antisymm (not_lt.mp hnot) ((packedDensity P hn).nonneg x)

theorem packedDensity_mass_pos (P : Representation J.green gap) (hn : 0 < n) :
    0 < ∫ x, (packedDensity P hn).value x := by
  let m := packedDensity P hn
  let i : Fin n := ⟨0, hn⟩
  have hsupp : Ioo (P.left i) (P.right i) ⊆ Function.support m.value := fun x hx =>
    ((packedDensity_pos_iff P hn x).mpr ⟨i, Ioo_subset_Icc_self hx⟩).ne'
  rw [integral_pos_iff_support_of_nonneg m.nonneg m.integrable]
  refine lt_of_lt_of_le ?_ (measure_mono hsupp)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (packedDensity_cells_lt P i))

/-- The string density of a packed step density is positive exactly on the
images of the closed cells in the string coordinate. -/
theorem packedDensity_string_pos_iff (P : Representation J.green gap) (hn : 0 < n) (y : ℝ) :
    let m := packedDensity P hn
    let hm := packedDensity_mass_pos P hn
    let hc := packedDensity_compactSupport P hn
    let e := coordinateIso m hm hc
    0 < stringDensity m hm hc y ↔ ∃ i, y ∈ Icc (e (P.left i)) (e (P.right i)) := by
  intro m hm hc e
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : stringDensity m hm hc (e x) = m.value x * groundProduct m hm x^2 / varpi m hm :=
    stringDensity_at_coordinate m hm hc x
  have hU := groundProduct_pos m hm hc x
  have hV := varpi_pos m hm hc
  rw [hx, div_pos_iff_of_pos_right hV, mul_pos_iff_of_pos_right (pow_pos hU 2),
    packedDensity_pos_iff P hn x]
  simp only [mem_Icc, e.le_iff_le]

/-- Finitely many atoms and absolute continuity off them for every packed step density. -/
theorem packedDensity_theta_atoms (P : Representation J.green gap) (hn : 0 < n) :
    let m := packedDensity P hn
    let hm := packedDensity_mass_pos P hn
    let hc := packedDensity_compactSupport P hn
    let θ := stringTheta m hm hc
    {p : ℝ | 0 < θ {p}}.Finite ∧ θ.restrict {p : ℝ | 0 < θ {p}}ᶜ ≪ volume := by
  intro m hm hc θ
  let e := coordinateIso m hm hc
  exact stringTheta_atoms_of_intervals (fun i => e (P.left i)) (fun i => e (P.right i))
    (packedDensity_string_pos_iff P hn)

end
end PersymmetricExtremals.Chains.StringMeasure
