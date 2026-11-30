import PersymmetricExtremals.Jacobi.AppendixPruferSector

namespace PersymmetricExtremals

open Real Set
noncomputable section

variable {β : ℝ} {n : ℕ}

/-- Second angular derivative of the Liouville potential. -/
def appendixPotentialCurvature (β t : ℝ) : ℝ :=
  (1/4-β^2)/8 * ((cos (t/2)^2)⁻¹ + 3*sin (t/2)^2/(cos (t/2)^4))

theorem appendixPotentialSlope_hasDerivAt (β : ℝ) {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    HasDerivAt (appendixPotentialSlope β) (appendixPotentialCurvature β t) t := by
  let C := (1/4-β^2)/4
  have hc : 0<cos (t/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hs := ((hasDerivAt_sin (t/2)).comp t ((hasDerivAt_id t).div_const 2)).const_mul C
  have hd := ((hasDerivAt_cos (t/2)).comp t ((hasDerivAt_id t).div_const 2)).pow 3
  convert hs.div hd (pow_ne_zero _ hc.ne') using 1
  · rfl
  · dsimp [appendixPotentialCurvature,C]
    field_simp [hc.ne']
    ring

/-- The phase-coordinate first derivative of the amplitude, expressed
in the angular coordinate. -/
def appendixPhaseAmplitudePhaseSlope (hβ : -1 < β) (n : ℕ) (t : ℝ) : ℝ :=
  let N := shiftedSize β (n+1)
  let P := appendixPhaseSpeed hβ n t
  let V := edgePotential β t
  let F := appendixPotentialSlope β t
  F*N/P^3+(V^2/(N*P^2))*sin (2*pruferPhase hβ n t)

theorem appendixPhaseAmplitudePhaseSlope_eq (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (hP : appendixPhaseSpeed hβ n t ≠ 0) :
    appendixPhaseAmplitudePhaseSlope hβ n t =
      appendixPhaseAmplitudeSlope hβ n t/appendixPhaseSpeed hβ n t := by
  have hN := (shiftedSize_pos hβ (Nat.succ_pos n)).ne'
  unfold appendixPhaseAmplitudePhaseSlope appendixPhaseAmplitudeSlope
  dsimp only
  field_simp [hN,hP]

/-- The angular derivative of the phase-coordinate first derivative. -/
def appendixPhaseAmplitudePhaseSlopeDerivative (hβ : -1 < β) (n : ℕ) (t : ℝ) : ℝ :=
  let N := shiftedSize β (n+1)
  let P := appendixPhaseSpeed hβ n t
  let V := edgePotential β t
  let F := appendixPotentialSlope β t
  let φ := pruferPhase hβ n t
  let P₁ := F/N*cos φ^2-V/N*P*sin (2*φ)
  appendixPotentialCurvature β t*N/P^3 - 3*F*N*P₁/P^4 +
    (2*V*F/(N*P^2)-2*V^2*P₁/(N*P^3))*sin (2*φ) +
    2*V^2*cos (2*φ)/(N*P)

theorem appendixPhaseAmplitudePhaseSlope_hasDerivAt (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (-π) π) (hP : appendixPhaseSpeed hβ n t ≠ 0) :
    HasDerivAt (appendixPhaseAmplitudePhaseSlope hβ n)
      (appendixPhaseAmplitudePhaseSlopeDerivative hβ n t) t := by
  let N := shiftedSize β (n+1)
  let P := appendixPhaseSpeed hβ n
  let V := edgePotential β
  let F := appendixPotentialSlope β
  let φ := pruferPhase hβ n
  have hN := (shiftedSize_pos hβ (Nat.succ_pos n)).ne'
  have hφ : HasDerivAt φ (P t) t := pruferPhase_hasDerivAt hβ n ht
  have hp := appendixPhaseSpeed_hasDerivAt hβ n ht
  have hV := appendixPotential_hasDerivAt β ht
  have hF := appendixPotentialSlope_hasDerivAt β ht
  have hsin := (hasDerivAt_sin (2*φ t)).comp t (hφ.const_mul 2)
  have h₁ := (hF.mul_const N).div (hp.pow 3) (pow_ne_zero _ hP)
  have h₂ := ((hV.pow 2).div ((hp.pow 2).const_mul N)
      (mul_ne_zero hN (pow_ne_zero _ hP))).mul hsin
  convert h₁.add h₂ using 1
  · rfl
  · unfold appendixPhaseAmplitudePhaseSlopeDerivative
    dsimp [P,V,F,φ,N]
    field_simp [hN,hP]
    ring

end
end PersymmetricExtremals
