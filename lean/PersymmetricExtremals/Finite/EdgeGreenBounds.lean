import PersymmetricExtremals.Finite.EdgeGreenSpectrum
import PersymmetricExtremals.Chains.Continuum.ReferenceSpectrum

namespace PersymmetricExtremals

open Chains Continuum Matrix Real
open scoped BigOperators

noncomputable section

variable {n : ℕ} {J : Chains.Jacobi (n+1)} {ζ : Fin (n+1) → ℝ} {C₀ : ℝ}

theorem ChebyshevEdgeAtOne.finite_edge_bounds (h : ChebyshevEdgeAtOne J ζ C₀)
    (hn : 4*C₀≤(n:ℝ)+1) :
    let N : ℝ := (n:ℝ)+1
    let M := normalizedTrace J
    let γ := finiteEdgeGamma ζ
    let Λ := referenceEigenvalue 0
    C₀⁻¹≤M ∧ M≤C₀ ∧
    γ 0/(Λ*M)=(π^2/8)/((1-ζ 0)*J.green.trace) ∧
    |γ 0/(Λ*M)-1|≤2*C₀/N ∧
    (∀ k : ℕ, |sqrt (γ k/γ 0)-1/(2*(k:ℝ)+1)|≤2*C₀/N) := by
  intro N M γ Λ
  have hN : 0<N := by unfold N; positivity
  have hC : 0<C₀ := lt_of_lt_of_le zero_lt_one h.2.2.2.1
  have hd : 0<1-ζ 0 := sub_pos.mpr (h.2.1 0).2
  have hM : M=J.green.trace/N^2 := by simp only [M,normalizedTrace,N,Nat.cast_succ]
  have hLo : C₀⁻¹≤M := by
    rw [hM]
    apply (le_div_iff₀ (sq_pos_of_pos hN)).2
    have hBase : N^2/C₀≤J.green.trace := h.2.2.2.2.1
    simpa only [div_eq_mul_inv,mul_comm] using hBase
  have hHi : M≤C₀ := by
    rw [hM]
    exact (div_le_iff₀ (sq_pos_of_pos hN)).2 h.2.2.2.2.2.1
  have hTrace : 0<J.green.trace :=
    (div_pos (sq_pos_of_pos hN) hC).trans_le h.2.2.2.2.1
  have hγ : γ 0=(1-ζ 0)⁻¹/N^2 := by
    simp only [γ,finiteEdgeGamma,dite_eq_left (Nat.zero_lt_succ n), Fin.mk_zero, Nat.cast_succ, N]
  have hΛ : Λ=8/π^2 := by
    unfold Λ referenceEigenvalue
    norm_num
  have hRatio : γ 0/(Λ*M)=(π^2/8)/((1-ζ 0)*J.green.trace) := by
    rw [hγ,hΛ,hM]
    field_simp [hd.ne',hN.ne',hTrace.ne',pi_ne_zero]
  have hε : C₀/N≤1/4 := by
    apply (div_le_iff₀ hN).2
    linarith only [hn]
  have hErr : |(1-ζ 0)*J.green.trace-π^2/8|≤C₀/N := h.2.2.2.2.2.2.1
  have hPi : 9<π^2 := by nlinarith only [pi_gt_three,sq_nonneg (π-3)]
  have hSpecial : (1/2:ℝ)≤(1-ζ 0)*J.green.trace := by
    linarith only [(abs_le.mp hErr).1,hε,hPi]
  have hTop : |γ 0/(Λ*M)-1|≤2*C₀/N := by
    have hp := mul_pos hd hTrace
    rw [hRatio,div_sub_one hp.ne',abs_div,abs_of_pos hp,abs_sub_comm]
    apply (div_le_iff₀ hp).2
    have hm := mul_le_mul_of_nonneg_left hSpecial (show 0≤2*C₀/N by positivity)
    apply hErr.trans
    convert hm using 1
    ring
  refine ⟨hLo,hHi,hRatio,hTop,?_⟩
  intro k
  by_cases hk : k<n+1
  · let i : Fin (n+1) := ⟨k,hk⟩
    have hK : γ k=(1-ζ i)⁻¹/N^2 := by
      simp only [γ,finiteEdgeGamma,dite_eq_left hk, i, Nat.cast_succ, N]
    have hKpos : 0<1-ζ i := sub_pos.mpr (h.2.1 i).2
    have heq : γ k/γ 0=(1-ζ 0)/(1-ζ i) := by
      rw [hγ,hK]
      field_simp [hd.ne',hKpos.ne',hN.ne']
    rw [heq]
    have h' : |sqrt ((1-ζ 0)/(1-ζ i))-1/(2*(k:ℝ)+1)|≤C₀/N :=
      h.2.2.2.2.2.2.2 i
    exact h'.trans (div_le_div_of_nonneg_right (by linarith only [hC]) hN.le)
  · have hK : γ k=0 := by simp only [γ,finiteEdgeGamma,dite_eq_right hk]
    rw [hK,zero_div,sqrt_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    have hh : N≤(k:ℝ) := by unfold N; exact_mod_cast le_of_not_gt hk
    have hPad : 1/(2*(k:ℝ)+1)≤1/(2*N) :=
      one_div_le_one_div_of_le (show 0<2*N by positivity) (by linarith only [hh])
    apply hPad.trans
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith only [h.2.2.2.1]) hN.le

end
end PersymmetricExtremals
