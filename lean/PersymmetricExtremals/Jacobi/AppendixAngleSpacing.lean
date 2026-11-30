import PersymmetricExtremals.Jacobi.AppendixAngleBounds
import PersymmetricExtremals.Jacobi.EdgeZeroPhase
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace PersymmetricExtremals

open Real Set
noncomputable section

/-- The upper coefficient of the Liouville equation on intervals between
zeros, with the factor (N^2) removed. -/
def appendixPotentialFactor (β : ℝ) : ℝ :=
  max (1/4-β^2) 0 * π^2 / (4 * (2*sqrt (β+1))^2)

theorem appendixPotentialFactor_nonneg (β : ℝ) : 0 ≤ appendixPotentialFactor β :=
  div_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)) (by positivity)

theorem appendix_potential_upper {β : ℝ} (hβ : -1 < β) {n : ℕ}
    {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ edgeAngle hβ (Fin.last n)) :
    edgePotential β x ≤ appendixPotentialFactor β * shiftedSize β (n+1)^2 := by
  let N := shiftedSize β (n+1)
  let d := 2*sqrt (β+1)
  let a := max (1/4-β^2) 0
  have hN : 0 < N := shiftedSize_pos hβ (Nat.succ_pos _)
  have hd : 0 < d := mul_pos (by norm_num) (sqrt_pos.mpr (by linarith))
  have hxπ : x < π := hx.trans_lt (edgeAngle_properties hβ (Fin.last n)).1.2
  have hfar : d/N ≤ π-x := (edgeAngle_far hβ (Fin.last n)).trans (sub_le_sub_left hx _)
  have hcos : (π-x)/π ≤ cos (x/2) := by
    have h := mul_le_sin (x := π/2-x/2) (by linarith) (by linarith)
    rw [sin_pi_div_two_sub, show 2/π*(π/2-x/2) = (π-x)/π by ring] at h
    exact h
  have hp : 0 < (d/N)/π := div_pos (div_pos hd hN) pi_pos
  have hcmp := (div_le_div_of_nonneg_right hfar pi_pos.le).trans hcos
  have hpos := hp.trans_le hcmp
  unfold edgePotential appendixPotentialFactor
  change (1/4-β^2)/(4*cos (x/2)^2) ≤ (a*π^2/(4*d^2))*N^2
  calc
    _ ≤ a/(4*cos (x/2)^2) :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ a/(4*((d/N)/π)^2) := by
      apply div_le_div_of_nonneg_left (le_max_right _ _) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hcmp 2) (by norm_num)
    _ = _ := by
      field_simp [hd.ne',hN.ne',pi_ne_zero]

theorem appendix_phase_derivative_upper {β : ℝ} (hβ : -1 < β) (n : ℕ)
    {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ edgeAngle hβ (Fin.last n)) :
    deriv (pruferPhase hβ n) x ≤
      (1+appendixPotentialFactor β)*shiftedSize β (n+1) := by
  let N := shiftedSize β (n+1)
  let B := appendixPotentialFactor β
  have hN : 0 < N := shiftedSize_pos hβ (Nat.succ_pos _)
  have hx' : x ∈ Ioo (-π) π := ⟨by linarith [pi_pos],hx.trans_lt (edgeAngle_properties hβ _).1.2⟩
  rw [(pruferPhase_hasDerivAt hβ n hx').deriv]
  change N+(edgePotential β x/N)*cos (pruferPhase hβ n x)^2 ≤ (1+B)*N
  have hV : edgePotential β x/N ≤ B*N := by
    exact (div_le_iff₀ hN).mpr (by simpa only [pow_two,mul_assoc] using appendix_potential_upper hβ hx₀ hx)
  have hcos := cos_sq_le_one (pruferPhase hβ n x)
  have h := mul_le_mul hV hcos (sq_nonneg _) (mul_nonneg (appendixPotentialFactor_nonneg β) hN.le)
  linarith only [h,show (1+B)*N=N+B*N by ring]

theorem appendix_modelAngle_sub (β : ℝ) {n : ℕ} (i j : Fin (n+1)) :
    modelAngle β j - modelAngle β i = π*((j.val:ℝ)-i.val)/shiftedSize β (n+1) := by
  unfold modelAngle
  ring

theorem appendix_angle_gap {β : ℝ} (hβ : -1 < β) {n : ℕ} {i j : Fin (n+1)} (hij : i < j) :
    let N := shiftedSize β (n+1)
    let d := (j.val:ℝ)-i.val
    (π/(1+appendixPotentialFactor β))*d/N ≤ edgeAngle hβ j-edgeAngle hβ i ∧
    edgeAngle hβ j-edgeAngle hβ i ≤ (π+2*angleErrorConstant β)*d/N := by
  dsimp only
  let N := shiftedSize β (n+1)
  let d := (j.val:ℝ)-i.val
  let B := appendixPotentialFactor β
  let E := angleErrorConstant β
  let a := edgeAngle hβ i
  let b := edgeAngle hβ j
  have hN : 0 < N := shiftedSize_pos hβ (Nat.succ_pos _)
  have hE : 0 ≤ E := angleErrorConstant_nonneg β
  have hB : 0 ≤ B := appendixPotentialFactor_nonneg β
  have hab : a < b := edgeAngle_strictMono hβ n.succ hij
  have ha := (edgeAngle_properties hβ i).1
  have hb := (edgeAngle_properties hβ j).1
  have hlast : b ≤ edgeAngle hβ (Fin.last n) :=
    (edgeAngle_strictMono hβ n.succ).monotone (Fin.le_last _)
  have hdiff (x : ℝ) (hx : x ∈ Icc a b) :
      DifferentiableAt ℝ (pruferPhase hβ n) x :=
    (pruferPhase_hasDerivAt hβ n
      (show x ∈ Ioo (-π) π from ⟨by linarith [ha.1,hx.1,pi_pos],hx.2.trans_lt hb.2⟩)).differentiableAt
  have hC : ContinuousOn (pruferPhase hβ n) (Icc a b) :=
    fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
  have hD : DifferentiableOn ℝ (pruferPhase hβ n) (Ioo a b) :=
    fun x hx => (hdiff x ⟨hx.1.le,hx.2.le⟩).differentiableWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (pruferPhase hβ n) hab hC hD
  have hIndices : (1:ℝ) ≤ d := by
    have hk : i.val+1 ≤ j.val := hij
    have hl : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hk
    dsimp [d]
    linarith
  constructor
  · have hu := appendix_phase_derivative_upper hβ n
      (ha.1.le.trans hx.1.le) (hx.2.le.trans hlast)
    rw [he] at hu
    change (pruferPhase hβ n (edgeAngle hβ j) - pruferPhase hβ n (edgeAngle hβ i))/(b-a) ≤
      (1+B)*N at hu
    rw [pruferPhase_at_node hβ n j,pruferPhase_at_node hβ n i,
      show (((j.val:ℝ)+1/2)*π-((i.val:ℝ)+1/2)*π) = π*d by dsimp [d]; ring] at hu
    have hmul := (div_le_iff₀ (sub_pos.mpr hab)).mp hu
    have hden := mul_pos (by linarith : 0 < 1+B) hN
    change (π/(1+B))*d/N ≤ b-a
    calc
      _ = (π*d)/((1+B)*N) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ ≤ _ := (div_le_iff₀ hden).mpr (by linarith only [hmul,mul_comm ((1+B)*N) (b-a)])
  · have hi : modelAngle β i - a ≤ E/N := by
      rw [← neg_sub]
      exact (neg_le_abs _).trans (edgeAngle_global_error hβ n i)
    have hj : b - modelAngle β j ≤ E/N :=
      (le_abs_self _).trans (edgeAngle_global_error hβ n j)
    have hgap : modelAngle β j-modelAngle β i=π*d/N := appendix_modelAngle_sub β i j
    have hmul : (2*E)/N ≤ (2*E)*d/N := by
      apply div_le_div_of_nonneg_right _ hN.le
      have hu := mul_le_mul_of_nonneg_left hIndices (show 0 ≤ 2*E by positivity)
      simpa only [mul_one] using hu
    change b-a ≤ (π+2*E)*d/N
    rw [add_mul, add_div]
    have heq : (2*E)/N=2*(E/N) := by ring
    linarith only [hi,hj,hgap,hmul,heq]

end
end PersymmetricExtremals
