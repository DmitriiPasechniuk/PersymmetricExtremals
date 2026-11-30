import PersymmetricExtremals.Chains.SineContinuum.AxisKernelTailIntegral
import PersymmetricExtremals.Chains.SineContinuum.AxisSechIntegral
import PersymmetricExtremals.Chains.SineContinuum.NomeComplementBounds
import PersymmetricExtremals.Chains.SineContinuum.AxisNomeSmallSupport

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory

noncomputable section

theorem axisKernelTail_cutoff :
    axisTailT axisUB = π^2/axisEllCutoff ∧ 229/100 < π^2/axisEllCutoff := by
  refine ⟨?_, ?_⟩
  · rw [axisTailT, (axisNome_period_relations axisUB_pos).1, axisEll_axisUB]
    ring
  · rw [axisPeriod_cutoff_identity]
    linarith [axisEllCutoff_lower]

theorem axisKernelTail_nome_bounds {r : ℝ} (hr : 0 < r) (hr1 : r < 51/500)
    (hr2 : r^2 < 1/96) :
    (1-2*r^2)^2 ≤ nomePi r ∧ 19/20 ≤ nomePi r ∧
      (0 ≤ nomePiOne r ∧ nomePiOne r ≤ 32*r^2) := by
  obtain ⟨hp,_,h₀,h₁,_,_,_⟩ := nome_complement_bounds hr hr1 hr2
  exact ⟨nomePi_lower_detail hr hr2, hp, h₀.le, h₁⟩

theorem axisKernelTail_upper_bounds {u : ℝ} (hu : 0 < u) (hb : axisUB ≤ u) :
    0 < nomePiOne (axisComplementNome u) ∧
      nomePiOne (axisComplementNome u) ≤ 32*axisComplementNome u^2 := by
  obtain ⟨hr₁,hr₂,_,_⟩ := axis_complement_cutoff hu hb
  obtain ⟨_,_,h₁,h₂,_,_,_⟩ := nome_complement_bounds (exp_pos _) hr₁ hr₂
  exact ⟨h₁,h₂⟩

theorem axisKernelTail_certificate :
    IntegrableOn axisKernelTailIntegrand (Ioi 0) ∧
    IntegrableOn axisKernelTailEnvelope (Ioi (axisTailT axisUB)) ∧
    axisKernelTail = (∫ u in Ioi axisUB, axisKernelTailIntegrand u) ∧
    axisKernelTail ≤ (∫ t in Ioi (axisTailT axisUB), axisKernelTailEnvelope t) ∧
    (∫ t in Ioi (axisTailT axisUB), axisKernelTailEnvelope t) ≤
      900*(∫ t in Ioi (2:ℝ), t^3*exp (-7*t)) ∧
    900*(∫ t in Ioi (2:ℝ), t^3*exp (-7*t)) ≤ (14400/11)*exp (-14) ∧
    (14400/11)*exp (-14) < (1/500:ℝ) := by
  have hT := axisKernelTail_cutoff
  have hB : 229/100 ≤ axisTailT axisUB := by rw [hT.1]; exact hT.2.le
  refine axisKernelTail_of_bounds axisUB_pos hB
    (fun _ hu hb => axisR_nonneg_to_uB hu hb) ?_ ?_
  · exact axisKernelTail_nome_bounds
  · exact sigma_nome_upper

theorem axisKernelTail_lt : axisKernelTail < 1/500 := by
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄⟩ := axisKernelTail_certificate
  exact (h₁.trans (h₂.trans h₃)).trans_lt h₄

end

end PersymmetricExtremals.Chains.SineContinuum
