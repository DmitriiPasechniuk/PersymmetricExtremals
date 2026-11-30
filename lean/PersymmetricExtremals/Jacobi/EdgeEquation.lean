import PersymmetricExtremals.Jacobi.EdgeAngles
import PersymmetricExtremals.Jacobi.ClassicalEquation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace PersymmetricExtremals

open Real Polynomial Set
noncomputable section

private def edgeWeight (β t : ℝ) : ℝ := cos (t/2) ^ (β+1/2)

private def logWeightSlope (β t : ℝ) : ℝ := -(β+1/2)/2 * tan (t/2)

private def angularValue (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Jacobi.classical (-1/2) β n).eval (cos t)

private def angularSlope (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  -sin t * (Jacobi.classical (-1/2) β n).derivative.eval (cos t)

def edgeSolution (β : ℝ) (n : ℕ) (t : ℝ) : ℝ := edgeWeight β t * angularValue β n t

def edgeSolutionSlope (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  edgeWeight β t * (angularSlope β n t + logWeightSlope β t * angularValue β n t)

private theorem half_cos_pos {t : ℝ} (ht : t ∈ Ioo (-π) π) : 0 < cos (t/2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem edgeWeight_hasDerivAt (β : ℝ) {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    HasDerivAt (edgeWeight β) (logWeightSlope β t * edgeWeight β t) t := by
  have hc := half_cos_pos ht
  have h := (Real.hasDerivAt_cos (t/2)).comp t ((hasDerivAt_id t).div_const 2)
  convert (Real.hasDerivAt_rpow_const (p := β+1/2) (Or.inl hc.ne')).comp t h using 1
  · rfl
  · dsimp [logWeightSlope, edgeWeight]
    rw [rpow_sub_one hc.ne', tan_eq_sin_div_cos]
    ring

private theorem logWeightSlope_hasDerivAt (β : ℝ) {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    HasDerivAt (logWeightSlope β) (-(β+1/2)/4 / cos (t/2)^2) t := by
  convert ((Real.hasDerivAt_tan (half_cos_pos ht).ne').comp t
    ((hasDerivAt_id t).div_const 2)).const_mul (-(β+1/2)/2) using 1
  · rfl
  · ring

private theorem angularValue_hasDerivAt (β : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (angularValue β n) (angularSlope β n t) t := by
  convert ((Jacobi.classical (-1/2) β n).hasDerivAt (cos t)).comp t (Real.hasDerivAt_cos t) using 1
  · rfl
  · simp only [angularSlope]
    ring

theorem edgeSolution_hasDerivAt (β : ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    HasDerivAt (edgeSolution β n) (edgeSolutionSlope β n t) t := by
  convert (edgeWeight_hasDerivAt β ht).mul (angularValue_hasDerivAt β n t) using 1
  · rfl
  · unfold edgeSolutionSlope
    ring

/-- The Liouville equation extends through zero for the left exponent `-1/2`. -/
theorem edgeSolutionSlope_hasDerivAt (β : ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    HasDerivAt (edgeSolutionSlope β n)
      (-(shiftedSize β n ^ 2 + edgePotential β t) * edgeSolution β n t) t := by
  let P := Jacobi.classical (-1/2) β n
  let q := logWeightSlope β t
  let r := β + 1/2
  let q' := -r/4 / cos (t/2)^2
  let p := P.eval (cos t)
  let p' := P.derivative.eval (cos t)
  let p'' := P.derivative.derivative.eval (cos t)
  let w := edgeWeight β t
  have hc := (half_cos_pos ht).ne'
  have hA : HasDerivAt (angularSlope β n) (-cos t * p' + sin t ^ 2 * p'') t := by
    convert (Real.hasDerivAt_sin t).neg.mul
      (P.derivative.hasDerivAt (cos t) |>.comp t (Real.hasDerivAt_cos t)) using 1
    · rfl
    · simp only [Function.comp_apply, Pi.neg_apply, p', p'']
      ring
  have hq : q' + q^2 + (shiftedSize β n ^ 2 + edgePotential β t) = (n : ℝ)*(n+r) := by
    dsimp [q', q, r, logWeightSlope, shiftedSize, edgePotential]
    rw [tan_eq_sin_div_cos]
    field_simp [hc]
    linear_combination 64 * (β+1/2)^2 * sin_sq_add_cos_sq (t/2)
  have hcross : -cos t - 2*q*sin t = r - (r+1)*cos t := by
    have hs := sin_two_mul (t/2)
    have hc₂ := cos_two_mul (t/2)
    rw [show 2*(t/2) = t by ring] at hs hc₂
    dsimp [q, r, logWeightSlope]
    rw [hs, hc₂, tan_eq_sin_div_cos]
    field_simp [hc]
    linear_combination 4 * (β+1/2) * sin_sq_add_cos_sq (t/2)
  have hsin : sin t ^ 2 = 1-cos t^2 := by linarith [sin_sq_add_cos_sq t]
  have hode : sin t ^ 2*p'' + (r-(r+1)*cos t)*p' + (n:ℝ)*(n+r)*p = 0 := by
    have h := Jacobi.classical_ode (b := β) (by norm_num : -1 < (-1/2 : ℝ)) n (cos t)
    rw [hsin]
    dsimp [p, p', p'', P, r]
    linear_combination h
  convert (edgeWeight_hasDerivAt β ht).mul
      (hA.add ((logWeightSlope_hasDerivAt β ht).mul (angularValue_hasDerivAt β n t))) using 1
  · rfl
  · change -(shiftedSize β n ^ 2 + edgePotential β t) * (w*p) =
        (q*w)*(-sin t*p'+q*p) + w*((-cos t*p'+sin t^2*p'') + (q'*p+q*(-sin t*p')))
    linear_combination -w*hode - w*p*hq - w*p'*hcross

theorem edgeSolution_even (β : ℝ) (n : ℕ) (t : ℝ) : edgeSolution β n (-t) = edgeSolution β n t := by
  simp [edgeSolution, edgeWeight, angularValue, neg_div]

theorem edgeSolution_initial (β : ℝ) (n : ℕ) :
    edgeSolution β n 0 = Jacobi.endpointBinomial (-1/2) n ∧ edgeSolutionSlope β n 0 = 0 := by
  simp [edgeSolution, edgeSolutionSlope, edgeWeight, angularValue, angularSlope, logWeightSlope,
    Jacobi.classical_one]

theorem edgeSolution_nontrivial {β : ℝ} (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    edgeSolution β (n+1) t ≠ 0 ∨ edgeSolutionSlope β (n+1) t ≠ 0 := by
  by_cases hu : edgeSolution β (n+1) t = 0
  · right
    have hw : edgeWeight β t ≠ 0 := (rpow_pos_of_pos (half_cos_pos ht) _).ne'
    have hz : angularValue β (n+1) t = 0 := (mul_eq_zero.mp hu).resolve_left hw
    have ha : -1 < (-1/2 : ℝ) := by norm_num
    obtain ⟨i, hi⟩ := (Jacobi.classical_zero_iff ha hβ (n+1) (cos t)).mp hz
    have hc : cos t ∈ Ioo (-1) 1 := hi ▸ Jacobi.nodes_interval ha hβ i
    have hs : sin t ≠ 0 := by
      intro hh
      have h := sin_sq_add_cos_sq t
      rw [hh, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add] at h
      rcases sq_eq_one_iff.mp h with h | h <;> linarith [hc.1, hc.2]
    have hP : (Jacobi.classical (-1/2) β (n+1)).derivative.eval (cos t) ≠ 0 :=
      hi ▸ Jacobi.classical_simple_roots ha hβ n i
    unfold edgeSolutionSlope angularSlope
    rw [hz, mul_zero, add_zero]
    exact mul_ne_zero hw (mul_ne_zero (neg_ne_zero.mpr hs) hP)
  · exact Or.inl hu

theorem edgeSolution_zero_iff {β : ℝ} (hβ : -1 < β) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ico 0 π) :
    edgeSolution β n t = 0 ↔ ∃ i : Fin n, edgeAngle hβ i = t := by
  have hw : edgeWeight β t ≠ 0 :=
    (rpow_pos_of_pos (half_cos_pos ⟨by linarith [ht.1, pi_pos], ht.2⟩) _).ne'
  rw [edgeSolution, mul_eq_zero, or_iff_right hw, angularValue,
    Jacobi.classical_zero_iff (by norm_num) hβ]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change arccos ((Jacobi.nodes _ _ _ _ _).value i) = _
    rw [hi, arccos_cos ht.1 ht.2.le]
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [← hi]; exact (edgeAngle_properties hβ i).2.symm⟩

theorem edgeSolution_measurable (β : ℝ) (n : ℕ) : Measurable (edgeSolution β n) := by
  unfold edgeSolution edgeWeight angularValue
  fun_prop

theorem edgeSolutionSlope_measurable (β : ℝ) (n : ℕ) : Measurable (edgeSolutionSlope β n) := by
  let P := Jacobi.classical (-1/2) β n
  have hp : Measurable (fun x => P.derivative.eval x) := P.derivative.continuous.measurable
  have hf : Measurable (fun t => P.eval (cos t)) := P.continuous.measurable.comp continuous_cos.measurable
  unfold edgeSolutionSlope edgeWeight angularValue angularSlope logWeightSlope
  change Measurable (fun t => cos (t/2) ^ (β+1/2) *
    (-sin t * P.derivative.eval (cos t) + (-(β+1/2)/2)*tan (t/2)*P.eval (cos t)))
  simp_rw [tan_eq_sin_div_cos]
  exact (by fun_prop : Measurable (fun t : ℝ => cos (t/2) ^ (β+1/2))).mul
    ((continuous_sin.measurable.neg.mul (hp.comp continuous_cos.measurable)).add
      ((by fun_prop : Measurable (fun t : ℝ => (-(β+1/2)/2)*(sin (t/2)/cos (t/2)))).mul hf))

end
end PersymmetricExtremals
