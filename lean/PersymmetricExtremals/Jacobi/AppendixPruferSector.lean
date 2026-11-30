import PersymmetricExtremals.Jacobi.AppendixPruferDrift

namespace PersymmetricExtremals

open Real Set MeasureTheory
noncomputable section

variable {β : ℝ} {n : ℕ}

/-- Constants for the inverse-square potential and its derivative. -/
def appendixPotentialAbsConstant (β : ℝ) : ℝ := |1/4-β^2| *π^2/4

def appendixPotentialSlopeAbsConstant (β : ℝ) : ℝ := |1/4-β^2| *π^3/4

/-- A sector cutoff that guarantees a phase speed of at least `N/2`. -/
def appendixPhaseCutoff (β : ℝ) : ℝ := 1+2*appendixPotentialAbsConstant β

private theorem appendixHalfAngle_cos_lower {t : ℝ} (ht : t ∈ Ico (0:ℝ) π) :
    (π-t)/π ≤ cos (t/2) := by
  have h := mul_le_sin (x := π/2-t/2)
    (by linarith only [ht.2]) (by linarith only [ht.1])
  rw [sin_pi_div_two_sub,show 2/π*(π/2-t/2)=(π-t)/π by ring] at h
  exact h

theorem appendixPotential_upper_far (β : ℝ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) π) :
    edgePotential β t ≤ max (1/4-β^2) 0*π^2/(4*(π-t)^2) := by
  let u := π-t
  let A := max (1/4-β^2) 0
  have hu : 0<u := sub_pos.mpr ht.2
  have hcos := appendixHalfAngle_cos_lower ht
  have hL : 0<u/π := div_pos hu pi_pos
  have hc : 0<cos (t/2) := hL.trans_le hcos
  unfold edgePotential
  calc
    _ ≤ A/(4*cos (t/2)^2) := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ A/(4*(u/π)^2) :=
      div_le_div_of_nonneg_left (le_max_right _ _) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hcos 2) (by norm_num))
    _ = _ := by change _ = A*π^2/(4*u^2); field_simp [hu.ne',pi_ne_zero]

theorem appendixPotential_abs_le (β : ℝ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) π) :
    |edgePotential β t| ≤ appendixPotentialAbsConstant β/(π-t)^2 := by
  let u := π-t
  have hu : 0<u := sub_pos.mpr ht.2
  have hcos := appendixHalfAngle_cos_lower ht
  have hL : 0<u/π := div_pos hu pi_pos
  have hc : 0<cos (t/2) := hL.trans_le hcos
  unfold edgePotential appendixPotentialAbsConstant
  rw [abs_div,abs_of_pos (show 0<4*cos (t/2)^2 from mul_pos (by norm_num) (sq_pos_of_pos hc))]
  calc
    _ ≤ |1/4-β^2| /(4*(u/π)^2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hcos 2) (by norm_num))
    _ = _ := by change _ = |1/4-β^2| *π^2/4/u^2; field_simp [hu.ne',pi_ne_zero]

theorem appendixPotentialSlope_abs_le (β : ℝ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) π) :
    |appendixPotentialSlope β t| ≤ appendixPotentialSlopeAbsConstant β/(π-t)^3 := by
  let u := π-t
  have hu : 0<u := sub_pos.mpr ht.2
  have hcos := appendixHalfAngle_cos_lower ht
  have hL : 0<u/π := div_pos hu pi_pos
  have hc : 0<cos (t/2) := hL.trans_le hcos
  unfold appendixPotentialSlope appendixPotentialSlopeAbsConstant
  rw [abs_div,abs_of_pos (pow_pos hc _),abs_mul,abs_div,abs_of_pos (by norm_num : 0<(4:ℝ))]
  calc
    _ ≤ (|1/4-β^2| /4)*1/cos (t/2)^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by positivity))
        (pow_pos hc _).le
    _ ≤ (|1/4-β^2| /4)*1/(u/π)^3 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hL _) (pow_le_pow_left₀ hL.le hcos 3)
    _ = _ := by change _ = |1/4-β^2| *π^3/4/u^3; field_simp [hu.ne',pi_ne_zero]

theorem appendixPhaseCutoff_le_speed (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) π)
    (hcut : appendixPhaseCutoff β ≤ shiftedSize β (n+1)*(π-t)) :
    let N := shiftedSize β (n+1)
    N/2 ≤ appendixPhaseSpeed hβ n t ∧ appendixPhaseSpeed hβ n t ≤ 2*N := by
  dsimp only
  let N := shiftedSize β (n+1)
  let u := π-t
  let A := appendixPotentialAbsConstant β
  let V := edgePotential β t
  let φ := pruferPhase hβ n t
  have hu : 0<u := sub_pos.mpr ht.2
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hA : 0≤A := by dsimp [A,appendixPotentialAbsConstant]; positivity
  have hcut' : 1+2*A≤N*u := hcut
  have hnu : 1≤N*u := by linarith only [hA,hcut']
  have hnu' : N*u≤N^2*u^2 := by nlinarith only [mul_le_mul_of_nonneg_right hnu (mul_nonneg hN.le hu.le)]
  have hA' : 2*A ≤ N^2*u^2 := (by linarith only [hcut'] : 2*A≤N*u).trans hnu'
  have h₀ : A/u^2 ≤ N^2/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hu)).mpr
    nlinarith only [hA']
  have hV : |V|≤N^2/2 := (appendixPotential_abs_le β ht).trans h₀
  have hV' : |V/N|≤N/2 := by
    rw [abs_div,abs_of_pos hN]
    apply (div_le_iff₀ hN).mpr
    nlinarith only [hV]
  have hc : |V/N*cos φ^2| ≤ N/2 := by
    rw [abs_mul (V/N),abs_of_nonneg (sq_nonneg (cos φ))]
    calc
      _ ≤ |V/N| *1 := mul_le_mul_of_nonneg_left (cos_sq_le_one _) (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hV'
  change N/2 ≤ N+V/N*cos φ^2 ∧ N+V/N*cos φ^2 ≤ 2*N
  obtain ⟨h₁,h₂⟩ := abs_le.mp hc
  exact ⟨by linarith only [h₁],by linarith only [h₂,hN]⟩

/-- Constant for the derivative of the division-corrected oscillatory amplitude. -/
def appendixPhaseAmplitudeSlopeConstant (β : ℝ) : ℝ :=
  4*appendixPotentialSlopeAbsConstant β+2*(appendixPotentialAbsConstant β)^2

theorem appendixPhaseAmplitudeSlope_abs_le (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) π)
    (hcut : appendixPhaseCutoff β ≤ shiftedSize β (n+1)*(π-t)) :
    let N := shiftedSize β (n+1)
    let u := π-t
    |appendixPhaseAmplitudeSlope hβ n t| ≤ appendixPhaseAmplitudeSlopeConstant β/(N*u^3) := by
  dsimp only
  let N := shiftedSize β (n+1)
  let u := π-t
  let A := appendixPotentialAbsConstant β
  let B := appendixPotentialSlopeAbsConstant β
  let P := appendixPhaseSpeed hβ n t
  let φ := pruferPhase hβ n t
  let V := edgePotential β t
  let F := appendixPotentialSlope β t
  have hu : 0<u := sub_pos.mpr ht.2
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hA : 0≤A := by dsimp [A,appendixPotentialAbsConstant]; positivity
  have hB : 0≤B := by dsimp [B,appendixPotentialSlopeAbsConstant]; positivity
  have hcut' : 1+2*A≤N*u := hcut
  have hnu : 1≤N*u := by linarith only [hA,hcut']
  have hPl : N/2 ≤ P := (appendixPhaseCutoff_le_speed hβ n ht hcut).1
  have hP : 0<P := (by positivity : 0<N/2).trans_le hPl
  have hV : |V| ≤ A/u^2 := appendixPotential_abs_le β ht
  have hF : |F| ≤ B/u^3 := appendixPotentialSlope_abs_le β ht
  have h₁ : |F*N/P^2| ≤ 4*B/(N*u^3) := by
    rw [abs_div,abs_mul,abs_of_pos hN,abs_of_pos (sq_pos_of_pos hP)]
    calc
      _ ≤ ((B/u^3)*N)/P^2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hF hN.le) (sq_nonneg _)
      _ ≤ ((B/u^3)*N)/(N/2)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hPl 2)
      _ = _ := by
        field_simp [hN.ne',hu.ne']
        ring
  have h₂ : |V^2*sin (2*φ)/(N*P)| ≤ 2*A^2/(N*u^3) := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg V),abs_of_pos (mul_pos hN hP)]
    have hVV : V^2 ≤ (A/u^2)^2 := by
      rw [← sq_abs V]
      exact pow_le_pow_left₀ (abs_nonneg _) hV 2
    have hcomp : N*u^3 ≤ N^2*u^4 := by
      have H := mul_le_mul_of_nonneg_right hnu (show 0≤N*u^3 by positivity)
      nlinarith only [H]
    calc
      _ ≤ ((A/u^2)^2*1)/(N*P) := div_le_div_of_nonneg_right
        (mul_le_mul hVV (abs_sin_le_one _) (abs_nonneg _) (sq_nonneg _)) (by positivity)
      _ ≤ ((A/u^2)^2*1)/(N*(N/2)) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hPl hN.le)
      _ = 2*A^2/(N^2*u^4) := by field_simp [hN.ne',hu.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hcomp
  change |F*N/P^2+V^2*sin (2*φ)/(N*P)| ≤ (4*B+2*A^2)/(N*u^3)
  calc
    _ ≤ |F*N/P^2| +|V^2*sin (2*φ)/(N*P)| := abs_add_le _ _
    _ ≤ 4*B/(N*u^3)+2*A^2/(N*u^3) := add_le_add h₁ h₂
    _ = _ := by ring

private theorem integral_inverse_far_cube {t : ℝ} (ht : t ∈ Ico (0:ℝ) π) :
    (∫ x in 0..t, 1/(π-x)^3) ≤ 1/(2*(π-t)^2) := by
  let f (x : ℝ) := 1/(2*(π-x)^2)
  have hpos (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) : 0<π-x := sub_pos.mpr (hx.2.trans_lt ht.2)
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) : HasDerivAt f (1/(π-x)^3) x := by
    have hden := (((hasDerivAt_const x π).sub (hasDerivAt_id x)).pow 2).const_mul 2
    have hz : 0<2*(π-x)^2 := mul_pos (by norm_num) (sq_pos_of_pos (hpos x hx))
    convert (hasDerivAt_const x (1:ℝ)).div hden hz.ne' using 1
    · rfl
    · dsimp
      field_simp [(hpos x hx).ne']
      ring
  have hc : ContinuousOn (fun x => 1/(π-x)^3) (Icc (0:ℝ) t) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      exact pow_ne_zero _ (hpos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => h x (by simpa only [uIcc_of_le ht.1] using hx))
    (hc.intervalIntegrable_of_Icc ht.1)]
  change f t-f 0 ≤ f t
  exact sub_le_self _ (by dsimp [f]; positivity)

theorem appendixPhaseRemainder_at_node_bound (hβ : -1 < β) (i : Fin (n+1))
    (hcut : appendixPhaseCutoff β ≤ shiftedSize β (n+1)*(π-edgeAngle hβ i)) :
    let N := shiftedSize β (n+1)
    let t := edgeAngle hβ i
    |appendixPhaseRemainder hβ n t| ≤
      appendixPhaseAmplitudeSlopeConstant β/(8*N^2*(π-t)^2) := by
  dsimp only
  let t := edgeAngle hβ i
  let N := shiftedSize β (n+1)
  let K := appendixPhaseAmplitudeSlopeConstant β
  let φ := pruferPhase hβ n
  let D := appendixPhaseAmplitudeSlope hβ n
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have ht : t ∈ Ico (0:ℝ) π := ⟨(edgeAngle_properties hβ i).1.1.le,(edgeAngle_properties hβ i).1.2⟩
  have hK : 0≤K := by dsimp [K,appendixPhaseAmplitudeSlopeConstant,appendixPotentialSlopeAbsConstant]; positivity
  have hcut' (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) :
      appendixPhaseCutoff β ≤ N*(π-x) := hcut.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 _) hN.le)
  have ht' (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) : x ∈ Ico (0:ℝ) π := ⟨hx.1,hx.2.trans_lt ht.2⟩
  have hdom : Icc (0:ℝ) t ⊆ Ioo (-π) π :=
    fun x hx => ⟨(neg_lt_zero.mpr pi_pos).trans_le hx.1,(ht' x hx).2⟩
  have hP (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) : appendixPhaseSpeed hβ n x ≠ 0 :=
    ((by positivity : 0<N/2).trans_le (appendixPhaseCutoff_le_speed hβ n (ht' x hx) (hcut' x hx)).1).ne'
  have hS : sin (2*φ t)=0 := appendixPhase_sin_double_at_node hβ i
  let F (x : ℝ) := D x*sin (2*φ x)
  let G (x : ℝ) := (K/N)*(1/(π-x)^3)
  have hF : ContinuousOn F (Icc (0:ℝ) t) := by
    have hf : ContinuousOn φ (Icc (0:ℝ) t) := fun _ hx =>
      (pruferPhase_hasDerivAt hβ n (hdom hx)).continuousAt.continuousWithinAt
    exact (appendixPhaseAmplitudeSlope_continuousOn hβ n hdom hP).mul
      (continuous_sin.comp_continuousOn (continuousOn_const.mul hf))
  have hG : ContinuousOn G (Icc (0:ℝ) t) := by
    apply continuousOn_const.mul
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      exact pow_ne_zero _ (sub_pos.mpr (ht' x hx).2).ne'
  have hI : |(∫ x in 0..t, F x)| ≤ (K/N)*(1/(2*(π-t)^2)) := by
    calc
      _ ≤ ∫ x in 0..t, |F x| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ x in 0..t, G x := by
        apply intervalIntegral.integral_mono_on ht.1
          ((continuous_abs.comp_continuousOn hF).intervalIntegrable_of_Icc ht.1)
          (hG.intervalIntegrable_of_Icc ht.1)
        intro x hx
        dsimp only [F,Function.comp_apply]
        rw [abs_mul]
        have hi : |D x| ≤ K/(N*(π-x)^3) := appendixPhaseAmplitudeSlope_abs_le hβ n (ht' x hx) (hcut' x hx)
        calc
          _ ≤ (K/(N*(π-x)^3))*1 := mul_le_mul hi (abs_sin_le_one _) (abs_nonneg _)
            (div_nonneg hK (mul_nonneg hN.le (pow_nonneg (sub_nonneg.mpr (ht' x hx).2.le) _)))
          _ = G x := by
            dsimp only [G]
            simp only [div_eq_mul_inv,mul_inv_rev]
            ring
      _ = (K/N)*(∫ x in 0..t, 1/(π-x)^3) := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (integral_inverse_far_cube ht) (by positivity)
  rw [appendixPhaseRemainder_parts hβ n ht hP]
  change |(appendixPhaseAmplitude hβ n t*sin (2*φ t)-(∫ x in 0..t, F x))/(4*N)| ≤ _
  rw [hS,mul_zero,zero_sub,abs_div,abs_neg,abs_of_pos (show 0<4*N by positivity)]
  have hEq : ((K/N)*(1/(2*(π-t)^2)))/(4*N) = K/(8*N^2*(π-t)^2) := by
    simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
    ring
  exact (div_le_div_of_nonneg_right hI (by positivity)).trans_eq hEq

end
end PersymmetricExtremals
