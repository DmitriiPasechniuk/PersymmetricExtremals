import PersymmetricExtremals.Jacobi.AppendixPruferDrift

namespace PersymmetricExtremals

open Real Set MeasureTheory
noncomputable section

variable {β : ℝ} {n : ℕ}

/-- Squared amplitude of the scaled Liouville state. -/
def appendixEdgeEnergy (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (edgeSolution β (n+1) t)^2+
    (edgeSolutionSlope β (n+1) t/shiftedSize β (n+1))^2

def appendixEdgeEnergySlope (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  let N := shiftedSize β (n+1)
  let V := -(edgePotential β t/N)
  V*(2*edgeSolution β (n+1) t*(edgeSolutionSlope β (n+1) t/N))

theorem appendixEdgeEnergy_pos (hβ : -1 < β) (n : ℕ) {t : ℝ} (ht : t∈Ioo (-π) π) :
    0<appendixEdgeEnergy β n t := by
  have hN := (shiftedSize_pos hβ (Nat.succ_pos n)).ne'
  rcases edgeSolution_nontrivial hβ n ht with hn | hn
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (div_ne_zero hn hN))

theorem appendixEdgeEnergy_hasDerivAt (hβ : -1 < β) (n : ℕ) {t : ℝ} (ht : t∈Ioo (-π) π) :
    HasDerivAt (appendixEdgeEnergy β n) (appendixEdgeEnergySlope β n t) t := by
  let N := shiftedSize β (n+1)
  let U := edgeSolution β (n+1)
  let V := edgeSolutionSlope β (n+1)
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hU : HasDerivAt U (V t) t := edgeSolution_hasDerivAt β (n+1) ht
  have hV : HasDerivAt V (-(N^2+edgePotential β t)*U t) t :=
    edgeSolutionSlope_hasDerivAt β (n+1) ht
  convert (hU.pow 2).add ((hV.div_const N).pow 2) using 1
  · rfl
  · dsimp [appendixEdgeEnergySlope,U,V,N]
    norm_num
    have hNp : shiftedSize β (n+1)≠0 := hN.ne'
    field_simp [hNp]
    ring

theorem appendixEdgeEnergySlope_abs_le (hβ : -1 < β) (n : ℕ) {t : ℝ} :
    |appendixEdgeEnergySlope β n t|≤
      (|edgePotential β t| /shiftedSize β (n+1))*appendixEdgeEnergy β n t := by
  let N := shiftedSize β (n+1)
  let U := edgeSolution β (n+1) t
  let V := edgeSolutionSlope β (n+1) t/N
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have h : |2*U*V|≤U^2+V^2 := by
    rw [abs_mul (2*U) V,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    nlinarith only [sq_nonneg (|U|-|V|),sq_abs U,sq_abs V]
  change |-(edgePotential β t/N)*(2*U*V)|≤(|edgePotential β t| /N)*(U^2+V^2)
  rw [abs_mul,abs_neg,abs_div,abs_of_pos hN]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem appendixEdgeEnergy_log_variation (hβ : -1 < β) (n : ℕ) {t : ℝ}
    (ht : t∈Ico (0:ℝ) π) :
    |log (appendixEdgeEnergy β n t)-log (appendixEdgeEnergy β n 0)|≤
      (1/shiftedSize β (n+1))*(∫ x in 0..t, |edgePotential β x|) := by
  let N := shiftedSize β (n+1)
  let E := appendixEdgeEnergy β n
  let D := appendixEdgeEnergySlope β n
  let f (x : ℝ) := log (E x)
  let F (x : ℝ) := D x/E x
  let W (x : ℝ) := |edgePotential β x| /N
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hdom (x : ℝ) (hx : x∈Icc (0:ℝ) t) : x∈Ioo (-π) π :=
    ⟨(neg_lt_zero.mpr pi_pos).trans_le hx.1,hx.2.trans_lt ht.2⟩
  have hE (x : ℝ) (hx : x∈Icc (0:ℝ) t) : 0<E x := appendixEdgeEnergy_pos hβ n (hdom x hx)
  have hc : ContinuousOn E (Icc (0:ℝ) t) := fun x hx =>
    (appendixEdgeEnergy_hasDerivAt hβ n (hdom x hx)).continuousAt.continuousWithinAt
  have hV : ContinuousOn (edgePotential β) (Icc (0:ℝ) t) := fun x hx =>
    (appendixPotential_hasDerivAt β (hdom x hx)).continuousAt.continuousWithinAt
  have hu : ContinuousOn (edgeSolution β (n+1)) (Icc (0:ℝ) t) := fun x hx =>
    (edgeSolution_hasDerivAt β (n+1) (hdom x hx)).continuousAt.continuousWithinAt
  have hv : ContinuousOn (edgeSolutionSlope β (n+1)) (Icc (0:ℝ) t) := fun x hx =>
    (edgeSolutionSlope_hasDerivAt β (n+1) (hdom x hx)).continuousAt.continuousWithinAt
  have h2u : ContinuousOn (fun x => 2*edgeSolution β (n+1) x) (Icc (0:ℝ) t) :=
    continuousOn_const.mul hu
  have hd : ContinuousOn D (Icc (0:ℝ) t) :=
    ((hV.div_const N).neg).mul (h2u.mul (hv.div_const N))
  have hF : IntervalIntegrable F volume 0 t :=
    (hd.div hc (fun x hx => (hE x hx).ne')).intervalIntegrable_of_Icc ht.1
  have hW : IntervalIntegrable W volume 0 t := (hV.abs.div_const N).intervalIntegrable_of_Icc ht.1
  have hD (x : ℝ) (hx : x∈Icc (0:ℝ) t) : HasDerivAt f (F x) x := by
    have H := (hasDerivAt_log (hE x hx).ne').comp x
      (appendixEdgeEnergy_hasDerivAt hβ n (hdom x hx))
    convert H using 1
    · rfl
    · simp only [F,D,div_eq_mul_inv,mul_comm]
  have hI : (∫ x in 0..t, F x)=f t-f 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hD x (by simpa only [uIcc_of_le ht.1] using hx)) hF
  have hBound : |(∫ x in 0..t, F x)|≤∫ x in 0..t, W x := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
    apply intervalIntegral.integral_mono_on ht.1 hF.abs hW
    intro x hx
    change |D x/E x|≤W x
    rw [abs_div,abs_of_pos (hE x hx)]
    exact (div_le_iff₀ (hE x hx)).mpr (appendixEdgeEnergySlope_abs_le hβ n)
  change |f t-f 0|≤_
  rw [← hI]
  refine hBound.trans_eq ?_
  simp only [W,N,div_eq_inv_mul,intervalIntegral.integral_const_mul,mul_one]

theorem appendixEdgeEnergy_at_node_comparable (hβ : -1 < β) (i : Fin (n+1)) :
    let K := angleErrorConstant β
    let E := appendixEdgeEnergy β n
    let t := edgeAngle hβ i
    exp (-K)*E 0≤E t ∧ E t≤exp K*E 0 := by
  dsimp only
  let K := angleErrorConstant β
  let E := appendixEdgeEnergy β n
  let t := edgeAngle hβ i
  let N := shiftedSize β (n+1)
  let d := 2*sqrt (β+1)
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hd : 0<d := by dsimp [d]; positivity [show 0<β+1 by linarith only [hβ]]
  have ht : t∈Ioo (0:ℝ) π := (edgeAngle_properties hβ i).1
  have ht' : t∈Ico (0:ℝ) π := ⟨ht.1.le,ht.2⟩
  have hE₀ : 0<E 0 := appendixEdgeEnergy_pos hβ n ⟨neg_lt_zero.mpr pi_pos,pi_pos⟩
  have hEt : 0<E t := appendixEdgeEnergy_pos hβ n
    ⟨(neg_lt_zero.mpr pi_pos).trans ht.1,ht.2⟩
  have hU : N*(π-t)≥d := by
    have H := (div_le_iff₀ hN).mp (edgeAngle_far hβ i)
    simpa only [mul_comm] using H
  have hA : |log (E t)-log (E 0)|≤K := by
    calc
      _ ≤ (1/N)*(∫ x in 0..t, |edgePotential β x|) := appendixEdgeEnergy_log_variation hβ n ht'
      _ = |1/4-β^2| /(2*N)*tan (t/2) := (pruferPhase_error_integral hβ n ht').2
      _ ≤ |1/4-β^2| /(2*N)*(2/(π-t)) :=
        mul_le_mul_of_nonneg_left (appendix_tan_half_upper ht) (by positivity)
      _ = |1/4-β^2| /(N*(π-t)) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ ≤ K := div_le_div_of_nonneg_left (abs_nonneg _) hd hU
  rw [← log_div hEt.ne' hE₀.ne'] at hA
  obtain ⟨h₁,h₂⟩ := abs_le.mp hA
  have hExp₁ := exp_le_exp.mpr h₁
  have hExp₂ := exp_le_exp.mpr h₂
  rw [exp_log (div_pos hEt hE₀)] at hExp₁ hExp₂
  exact ⟨(le_div_iff₀ hE₀).mp hExp₁,(div_le_iff₀ hE₀).mp hExp₂⟩

end
end PersymmetricExtremals
