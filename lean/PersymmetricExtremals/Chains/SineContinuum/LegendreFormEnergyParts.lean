import PersymmetricExtremals.Chains.SineContinuum.LegendreFormSmoothness
import PersymmetricExtremals.Chains.SineContinuum.LegendreFormGreen

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set MeasureTheory
noncomputable section

def kernelGradientEnergy (t s : ℝ) : ℝ :=
  sin s*(deriv (fun x => kernel x t) s)^2

def kernelPotentialEnergy (t s : ℝ) : ℝ := (1/4)*sin s*(kernel s t)^2

theorem kernelGradientEnergy_nonneg (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) π) :
    0 ≤ kernelGradientEnergy t s :=
  mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2) (sq_nonneg _)

theorem kernel_energy_parts {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    IntervalIntegrable (kernelGradientEnergy t) volume 0 π ∧
    IntervalIntegrable (kernelPotentialEnergy t) volume 0 π ∧
    (∫ s in 0..π, kernelGradientEnergy t s)+(∫ s in 0..π, kernelPotentialEnergy t s)=kernel t t := by
  have hP : ContinuousOn (kernelPotentialEnergy t) (Icc (0:ℝ) π) :=
    ((continuousOn_const (c := (1/4:ℝ))).mul continuous_sin.continuousOn).mul
      ((kernel_continuousOn_closed ht).pow 2)
  have hpi : IntervalIntegrable (kernelPotentialEnergy t) volume 0 π :=
    hP.intervalIntegrable_of_Icc pi_pos.le
  obtain ⟨hE,hEq⟩ := kernel_energy ht
  have he : (fun s => energyDensity (fun x => kernel x t) s - kernelPotentialEnergy t s) =
      kernelGradientEnergy t := by
    funext s
    unfold energyDensity kernelPotentialEnergy kernelGradientEnergy
    ring
  have hgi := hE.sub hpi
  rw [he] at hgi
  refine ⟨hgi,hpi,?_⟩
  rw [← intervalIntegral.integral_add hgi hpi]
  change (∫ s in 0..π, kernelGradientEnergy t s+kernelPotentialEnergy t s) = _
  rw [← hEq,energy]
  apply intervalIntegral.integral_congr
  intro s _
  unfold energyDensity kernelGradientEnergy kernelPotentialEnergy
  ring

end
end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
