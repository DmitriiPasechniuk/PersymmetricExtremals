import PersymmetricExtremals.Chains.SineContinuum.AxisLegendrePairingConvergence
import PersymmetricExtremals.Chains.SineContinuum.ProfileAbelObjects

/-! The real consequences of the first contour equality in (6.2). -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set

theorem axisLegendre_representation_of_contour (n : ℕ)
    (hContour : profileXi n = 8*profileFrequency n^2*
      (∫ u in Ioi (0:ℝ), axisR u*deriv (axisLegendreW n) u)) :
    IntegrableOn (fun u => axisR u*deriv (axisLegendreW n) u) (Ioi 0) ∧
    IntegrableOn (fun u => deriv axisR u*axisLegendreW n u) (Ioi 0) ∧
    IntegrableOn (fun u => axisXiZero u*axisLegendreW n u) (Ioi 0) ∧
    profileXi n = -8*profileFrequency n^2*(∫ u in Ioi (0:ℝ), deriv axisR u*axisLegendreW n u) ∧
    profileXi n = 2*(∫ u in Ioi (0:ℝ), axisXiZero u*axisLegendreW n u) := by
  obtain ⟨h₁,h₂,h₃,hPart,hV,hXi⟩ := axisLegendre_real_pairing n
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · rw [hContour,hPart]
    ring
  · change (∫ u in Ioi (0:ℝ), axisR u*axisThirdOrder (axisLegendreW n) u) =
      4*profileFrequency n^2*(∫ u in Ioi (0:ℝ), axisR u*deriv (axisLegendreW n) u) at hV
    linear_combination hContour-2*hV+2*hXi

theorem axisLegendre_shifted_representation_of_contour (n : ℕ)
    (hContour : profileXi n = 8*profileFrequency n^2*
      (∫ u in Ioi (0:ℝ), axisR u*deriv (axisLegendreW n) u)) :
    IntegrableOn (fun u => axisXiOne u*axisLegendreW n u) (Ioi 0) ∧
    profileXiTilde n = 2*(∫ u in Ioi (0:ℝ), axisXiZero u*axisLegendreW n u)+
      4*(∫ u in Ioi (0:ℝ), deriv axisR u*axisLegendreW n u) ∧
    profileXiTilde n = 2*(∫ u in Ioi (0:ℝ), axisXiOne u*axisLegendreW n u) := by
  let W := axisLegendreW n
  let ν := profileFrequency n
  let X := ∫ u in Ioi (0:ℝ), axisXiZero u*W u
  let Y := ∫ u in Ioi (0:ℝ), deriv axisR u*W u
  obtain ⟨_,h₂,h₃,hR,hX⟩ := axisLegendre_representation_of_contour n hContour
  have hν : 0 < ν := by dsimp [ν,profileFrequency]; positivity
  have he : EqOn (fun u => axisXiZero u*W u+2*(deriv axisR u*W u))
      (fun u => axisXiOne u*W u) (Ioi 0) := by
    intro u _
    dsimp [axisXiOne]
    ring
  have hi : IntegrableOn (fun u => axisXiZero u*W u+2*(deriv axisR u*W u)) (Ioi 0) :=
    h₃.add (h₂.const_mul 2)
  have hI : IntegrableOn (fun u => axisXiOne u*W u) (Ioi 0) := hi.congr_fun he measurableSet_Ioi
  have hZ : (∫ u in Ioi (0:ℝ), axisXiOne u*W u) = X+2*Y := by
    rw [← setIntegral_congr_fun measurableSet_Ioi he,integral_add h₃ (h₂.const_mul 2),integral_const_mul]
  have hShifted : profileXiTilde n = 2*X+4*Y := by
    change profileXi n = -8*ν^2*Y at hR
    change profileXi n = 2*X at hX
    change (1-1/(2*ν^2))*profileXi n = 2*X+4*Y
    have hSub : profileXi n/(2*ν^2) = -4*Y := by
      rw [hR]
      field_simp [hν.ne']
      ring
    rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul,hSub,hX]
    ring
  exact ⟨hI,hShifted,by rw [hShifted,hZ]; ring⟩

theorem axisLegendre_shifted_difference_of_contour
    (hContour : ∀ n : ℕ, profileXi n = 8*profileFrequency n^2*
      (∫ u in Ioi (0:ℝ), axisR u*deriv (axisLegendreW n) u)) (n : ℕ) :
    profileXiTilde (n+1)-profileXiTilde n =
      -2*(∫ u in Ioi (0:ℝ), axisXiOne u*axisLegendreD n u) := by
  obtain ⟨hI,_,h⟩ := axisLegendre_shifted_representation_of_contour n (hContour n)
  obtain ⟨hI',_,h'⟩ := axisLegendre_shifted_representation_of_contour (n+1) (hContour (n+1))
  rw [h',h]
  have he : EqOn (fun u => axisXiOne u*axisLegendreD n u)
      (fun u => axisXiOne u*axisLegendreW n u-axisXiOne u*axisLegendreW (n+1) u) (Ioi 0) := by
    intro u _
    simp only [axisLegendreD,mul_sub]
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_sub hI hI']
  ring

end

end PersymmetricExtremals.Chains.SineContinuum
