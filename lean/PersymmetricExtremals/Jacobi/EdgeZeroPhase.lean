import PersymmetricExtremals.Jacobi.EdgePhase
import PersymmetricExtremals.Oscillation.IntegerCrossings

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Oscillation
noncomputable section

variable {β : ℝ} (hβ : -1 < β) (n : ℕ)

private def phaseIndex (t : ℝ) : ℝ := pruferPhase hβ n t / π - 1/2

private theorem cos_zero_iff_integer (x : ℝ) :
    cos x = 0 ↔ ∃ z : ℤ, x / π - 1/2 = (z : ℝ) := by
  have he : cos x = -sin (x - π/2) := by
    rw [← cos_add_pi_div_two, sub_add_cancel]
  rw [he, neg_eq_zero, sin_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h := (div_eq_iff pi_ne_zero).mpr hz.symm
    rw [sub_div] at h
    rw [show π/2/π = (1/2:ℝ) by field_simp [pi_ne_zero]] at h
    exact h
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h := congrArg (· * π) hz
    rw [sub_mul, div_mul_cancel₀ _ pi_ne_zero] at h
    linarith

private theorem phaseIndex_integer_iff {t : ℝ} (ht : t ∈ Ico 0 π) :
    (∃ z : ℤ, phaseIndex hβ n t = z) ↔ ∃ i : Fin (n+1), edgeAngle hβ i = t := by
  obtain ⟨R, hR, hu, _⟩ := pruferPhase_state hβ n
    ⟨by linarith [ht.1, pi_pos], ht.2⟩
  change (∃ z : ℤ, pruferPhase hβ n t / π - 1/2 = z) ↔ _
  rw [← cos_zero_iff_integer, ← edgeSolution_zero_iff hβ (n+1) ht, hu]
  exact (mul_eq_zero_iff_left hR.ne').symm

private theorem phaseIndex_increasing_at_integer {t : ℝ} (ht : t ∈ Ico 0 π)
    (h : ∃ z : ℤ, phaseIndex hβ n t = z) :
    HasDerivAt (phaseIndex hβ n) (shiftedSize β (n+1) / π) t := by
  have hc : cos (pruferPhase hβ n t) = 0 := (cos_zero_iff_integer _).mpr h
  have hd := ((pruferPhase_hasDerivAt hβ n
    ⟨by linarith [ht.1, pi_pos], ht.2⟩).div_const π).sub_const (1/2)
  change HasDerivAt (fun x => pruferPhase hβ n x / π - (1:ℝ)/2) _ t
  rw [hc, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero] at hd
  exact hd

private theorem phaseIndex_continuousOn {a b : ℝ} (ha : 0 ≤ a) (hb : b < π) :
    ContinuousOn (phaseIndex hβ n) (Icc a b) := by
  intro t ht
  have hd := pruferPhase_hasDerivAt hβ n
    (show t ∈ Ioo (-π) π from ⟨by linarith [ht.1, pi_pos], ht.2.trans_lt hb⟩)
  exact ((hd.div_const π).sub_const (1/2)).continuousAt.continuousWithinAt

private theorem phaseIndex_at_zero (i : Fin (n+1)) :
    ∃ z : ℤ, phaseIndex hβ n (edgeAngle hβ i) = z :=
  (phaseIndex_integer_iff hβ n
    ⟨(edgeAngle_properties hβ i).1.1.le, (edgeAngle_properties hβ i).1.2⟩).mpr ⟨i, rfl⟩

private theorem phaseIndex_at_node (i : Fin (n+1)) :
    phaseIndex hβ n (edgeAngle hβ i) = i.val := by
  have hmono := edgeAngle_strictMono hβ (n+1)
  have hspeed : 0 < shiftedSize β (n+1)/π := div_pos (shiftedSize_pos hβ (Nat.succ_pos n)) pi_pos
  have hder (j : Fin (n+1)) :
      HasDerivAt (phaseIndex hβ n) (shiftedSize β (n+1)/π) (edgeAngle hβ j) :=
    phaseIndex_increasing_at_integer hβ n
      ⟨(edgeAngle_properties hβ j).1.1.le, (edgeAngle_properties hβ j).1.2⟩
      (phaseIndex_at_zero hβ n j)
  suffices ∀ k (hk : k < n+1), phaseIndex hβ n (edgeAngle hβ ⟨k,hk⟩) = (k:ℝ) by
    exact this i.val i.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    let j : Fin (n+1) := ⟨0,hk⟩
    obtain ⟨z, hz⟩ := phaseIndex_at_zero hβ n j
    have ht := (edgeAngle_properties hβ j).1
    have hfree : ∀ x ∈ Ioo 0 (edgeAngle hβ j), ∀ w : ℤ, phaseIndex hβ n x ≠ w := by
      intro x hx w hw
      obtain ⟨u, hu⟩ := (phaseIndex_integer_iff hβ n ⟨hx.1.le,hx.2.trans ht.2⟩).mp ⟨w,hw⟩
      rw [← hu] at hx
      have he := hmono.lt_iff_lt.mp hx.2
      exact (not_lt_of_ge (Fin.zero_le u)) he
    have he := first_integer_crossing ht.1 (phaseIndex_continuousOn hβ n le_rfl ht.2)
      (by norm_num [phaseIndex]) hz (hder j) hspeed hfree
    simpa [he, j] using hz
  | succ k ih =>
    intro hk
    let a : Fin (n+1) := ⟨k,by omega⟩
    let b : Fin (n+1) := ⟨k+1,hk⟩
    have hab : a < b := by exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
    have ha : phaseIndex hβ n (edgeAngle hβ a) = ((k : ℤ) : ℝ) := by
      exact_mod_cast ih a.isLt
    obtain ⟨z, hz⟩ := phaseIndex_at_zero hβ n b
    have ht := (edgeAngle_properties hβ b).1.2
    have hfree : ∀ x ∈ Ioo (edgeAngle hβ a) (edgeAngle hβ b), ∀ w : ℤ,
        phaseIndex hβ n x ≠ w := by
      intro x hx w hw
      obtain ⟨j,hj⟩ := (phaseIndex_integer_iff hβ n
        ⟨(edgeAngle_properties hβ a).1.1.le.trans hx.1.le, hx.2.trans ht⟩).mp ⟨w,hw⟩
      rw [← hj] at hx
      exact (by
        have hl := hmono.lt_iff_lt.mp hx.1
        have hr := hmono.lt_iff_lt.mp hx.2
        change k < j.val at hl
        change j.val < k+1 at hr
        omega)
    have he := next_integer_crossing (hmono hab)
      (phaseIndex_continuousOn hβ n (edgeAngle_properties hβ a).1.1.le ht)
      ha hz (hder a) (hder b) hspeed hspeed hfree
    rw [he] at hz
    exact_mod_cast hz

/-- The phase at the (i+1)-st zero, including both signs of the potential. -/
theorem pruferPhase_at_node (i : Fin (n+1)) :
    pruferPhase hβ n (edgeAngle hβ i) = ((i.val:ℝ)+1/2)*π := by
  have h := phaseIndex_at_node hβ n i
  unfold phaseIndex at h
  exact (div_eq_iff pi_ne_zero).mp (by linarith only [h])

end
end PersymmetricExtremals
