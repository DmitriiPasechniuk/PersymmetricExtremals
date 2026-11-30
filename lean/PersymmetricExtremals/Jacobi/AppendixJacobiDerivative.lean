import PersymmetricExtremals.Jacobi.AppendixEdgeAmplitude
import PersymmetricExtremals.Jacobi.EndpointWallis

namespace PersymmetricExtremals

open Real Set Polynomial
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem appendixEdgeEnergy_initial (β : ℝ) (n : ℕ) :
    appendixEdgeEnergy β n 0=(Jacobi.endpointBinomial (-1/2) (n+1))^2 := by
  unfold appendixEdgeEnergy
  rw [(edgeSolution_initial β (n+1)).1,(edgeSolution_initial β (n+1)).2]
  simp

/-- Exact reciprocal derivative at a Jacobi root, in the
scaled Liouville amplitude. -/
theorem appendixJacobiDerivative_inverse_at_node (hβ : -1 < β) (i : Fin (n+1)) :
    let N := shiftedSize β (n+1)
    let t := edgeAngle hβ i
    let z := (articleNodes β hβ (n+1)).value i
    |(Jacobi.classical (-1/2) β (n+1)).derivative.eval z|⁻¹ =
      (2*sin (t/2)*(cos (t/2))^(β+3/2))/(N*sqrt (appendixEdgeEnergy β n t)) := by
  dsimp only
  let N := shiftedSize β (n+1)
  let t := edgeAngle hβ i
  let z := (articleNodes β hβ (n+1)).value i
  let P := Jacobi.classical (-1/2) β (n+1)
  let p := P.derivative.eval z
  let V := edgeSolutionSlope β (n+1) t
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have ht : t∈Ioo (0:ℝ) π := (edgeAngle_properties hβ i).1
  have hz : cos t=z := (edgeAngle_properties hβ i).2
  have hP : P.eval z=0 := (Jacobi.classical_zero_iff (by norm_num) hβ (n+1) z).mpr ⟨i,rfl⟩
  have hc : 0<cos (t/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [ht.1,pi_pos],by linarith only [ht.2]⟩
  have hsv : 0<sin t := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hV : V=(cos (t/2))^(β+1/2)*(-sin t*p) := by
    change (cos (t/2))^(β+1/2)*
      (-sin t*P.derivative.eval (cos t)+(-(β+1/2)/2*tan (t/2))*P.eval (cos t))=_
    rw [hz,hP,mul_zero,add_zero]
  have hU : edgeSolution β (n+1) t=0 :=
    (edgeSolution_zero_iff hβ (n+1) ⟨ht.1.le,ht.2⟩).mpr ⟨i,rfl⟩
  have hE : N*sqrt (appendixEdgeEnergy β n t)=|V| := by
    unfold appendixEdgeEnergy
    rw [hU,zero_pow (by norm_num : (2:ℕ)≠0),zero_add]
    change N*sqrt ((V/N)^2)=_
    rw [sqrt_sq_eq_abs,abs_div,abs_of_pos hN,mul_comm N,div_mul_cancel₀ _ hN.ne']
  have hsin := sin_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at hsin
  have hpow : (cos (t/2))^(β+3/2)=(cos (t/2))^(β+1/2)*cos (t/2) := by
    rw [show β+3/2=(β+1/2)+1 by ring,rpow_add hc,rpow_one]
  have hA := rpow_pos_of_pos hc (β+1/2)
  have hSB : |V| = (2*sin (t/2)*(cos (t/2))^(β+3/2))*|p| := by
    rw [hV,abs_mul,abs_mul,abs_of_pos hA,abs_neg,abs_of_pos hsv,hsin,hpow]
    ring
  have hnum : 0<2*sin (t/2)*(cos (t/2))^(β+3/2) :=
    mul_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (by linarith only [ht.1])
      (by linarith only [ht.2,pi_pos]))) (rpow_pos_of_pos hc _)
  change |p|⁻¹=(2*sin (t/2)*(cos (t/2))^(β+3/2))/(N*sqrt (appendixEdgeEnergy β n t))
  rw [hE,hSB,← div_div,div_self hnum.ne',one_div]

end
end PersymmetricExtremals
