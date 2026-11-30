import PersymmetricExtremals.Chains.SineContinuum.SpatialContourTails

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter MeasureTheory Set
open scoped Interval Topology ComplexConjugate

noncomputable section

private def contourAxisPair (n : ℕ) (u : ℝ) : ℂ :=
  let φ := spatialContourPhi ((u:ℂ)*I)
  (φ^2+conj (φ^2))*((deriv (axisLegendreW n) u:ℝ):ℂ)

private theorem contourAxisPair_eq (n : ℕ) {u : ℝ} (hu : 0<u) :
    contourAxisPair n u =
      spatialContourIntegrand n ((u:ℂ)*I)-
        spatialContourIntegrand n ((Real.pi:ℂ)+(u:ℂ)*I) := by
  have hR : spatialContourPhi ((Real.pi:ℂ)+(u:ℂ)*I) =
      conj (spatialContourPhi ((u:ℂ)*I)) := by
    have h := spatialContourPhi_reflect ((u:ℂ)*I)
    simpa only [map_mul,conj_ofReal,conj_I,mul_neg,sub_neg_eq_add] using h
  unfold contourAxisPair
  simp only [spatialContourIntegrand,spatialContourZDerivative_left n hu,
    spatialContourZDerivative_right n hu,hR,map_pow]
  ring

private theorem contourAxisPair_integrable (n : ℕ) :
    IntegrableOn (contourAxisPair n) (Ioi (0:ℝ)) := by
  have hL : IntegrableOn (fun u : ℝ => spatialContourIntegrand n ((u:ℂ)*I)) (Ioi 0) := by
    simpa only [Complex.ofReal_zero,zero_add] using spatialContourIntegrand_side_integrable n
      (show (0:ℝ)∈Icc (0:ℝ) Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
  have hR := spatialContourIntegrand_side_integrable n
    (show Real.pi∈Icc (0:ℝ) Real.pi from ⟨Real.pi_pos.le,le_rfl⟩)
  refine (hL.sub hR).congr_fun (fun u hu => ?_) measurableSet_Ioi
  exact (contourAxisPair_eq n hu).symm

private theorem contourAxisPair_real (n : ℕ) {u : ℝ} (hu : 0<u) :
    (contourAxisPair n u).re = -8*(axisR u*deriv (axisLegendreW n) u) := by
  have h := spatialContourPhi_left_real_square hu
  unfold contourAxisPair
  simp only [add_re,add_im,mul_re,ofReal_re,ofReal_im,conj_re,mul_zero,sub_zero]
  rw [h]
  ring

/-- Absolute convergence and the complex boundary identity in the proof of (6.2). -/
theorem spatialContour_boundary_explicit (n : ℕ) :
    IntegrableOn (contourAxisPair n) (Ioi (0:ℝ)) ∧
    (∫ θ in (0:ℝ)..Real.pi, spatialContourIntegrand n (θ:ℂ))-
      I*(∫ u in Ioi (0:ℝ), contourAxisPair n u)=0 := by
  have hL : IntegrableOn (fun u : ℝ => spatialContourIntegrand n ((u:ℂ)*I)) (Ioi 0) := by
    simpa only [Complex.ofReal_zero,zero_add] using spatialContourIntegrand_side_integrable n
      (show (0:ℝ)∈Icc (0:ℝ) Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
  have hR := spatialContourIntegrand_side_integrable n
    (show Real.pi∈Icc (0:ℝ) Real.pi from ⟨Real.pi_pos.le,le_rfl⟩)
  have hE : (∫ u in Ioi (0:ℝ), contourAxisPair n u) =
      (∫ u in Ioi (0:ℝ), spatialContourIntegrand n ((u:ℂ)*I)) -
      (∫ u in Ioi (0:ℝ), spatialContourIntegrand n ((Real.pi:ℂ)+(u:ℂ)*I)) := by
    rw [← integral_sub hL hR]
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ hu => contourAxisPair_eq n hu)
  refine ⟨contourAxisPair_integrable n,?_⟩
  rw [hE]
  linear_combination spatialContourIntegrand_boundary n

private theorem contour_bottom_im (n : ℕ) :
    (∫ θ in (0:ℝ)..Real.pi, spatialContourIntegrand n (θ:ℂ)).im =
      Real.pi*(∫ θ in (0:ℝ)..Real.pi,
        sineDensity (θ/Real.pi)^2*spatialFerrersPairDerivative n θ) := by
  have hC : ContinuousOn (fun θ : ℝ => spatialContourIntegrand n (θ:ℂ))
      (Icc (0:ℝ) Real.pi) :=
    (spatialContourIntegrand_continuousOn n).comp Complex.continuous_ofReal.continuousOn
      (fun θ hθ => ⟨hθ,show 0≤(θ:ℂ).im by simp⟩)
  have hI := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) Real.pi_pos.le hC
  have hm := integral_im ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).1 hI)
  change (∫ θ in Ioo (0:ℝ) Real.pi, (spatialContourIntegrand n (θ:ℂ)).im) =
    (∫ θ in Ioo (0:ℝ) Real.pi, spatialContourIntegrand n (θ:ℂ)).im at hm
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo]
  rw [← hm,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  change ((spatialContourPhi (θ:ℂ))^2*spatialContourZDerivative n (θ:ℂ)).im =
    Real.pi*(sineDensity (θ/Real.pi)^2*spatialFerrersPairDerivative n θ)
  rw [spatialContourPhi_bottom hθ,← Complex.ofReal_pow,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,spatialContourZDerivative_bottom_im n hθ]
  ring

/-- Imaginary part of the rotated contour and the first concrete representation of `ξ_n`. -/
theorem spatialContour_coefficient (n : ℕ) :
    IntegrableOn (fun u : ℝ => axisR u*deriv (axisLegendreW n) u) (Ioi 0) ∧
    Real.pi*(∫ θ in (0:ℝ)..Real.pi,
        sineDensity (θ/Real.pi)^2*spatialFerrersPairDerivative n θ) +
      8*(∫ u in Ioi (0:ℝ), axisR u*deriv (axisLegendreW n) u)=0 ∧
    profileXi n=8*profileFrequency n^2*(∫ u in Ioi (0:ℝ), axisR u*deriv (axisLegendreW n) u) := by
  obtain ⟨hi,hC⟩ := spatialContour_boundary_explicit n
  have hiR : IntegrableOn (fun u => (contourAxisPair n u).re) (Ioi (0:ℝ)) :=
    Complex.reCLM.integrable_comp hi
  have hE (u : ℝ) (hu : u∈Ioi (0:ℝ)) :
      (-1/8:ℝ)*(contourAxisPair n u).re=axisR u*deriv (axisLegendreW n) u := by
    rw [contourAxisPair_real n hu]
    ring
  have hRI : IntegrableOn (fun u => axisR u*deriv (axisLegendreW n) u) (Ioi (0:ℝ)) :=
    (integrableOn_congr_fun hE measurableSet_Ioi).1 (hiR.const_mul _)
  have hJ : (∫ u in Ioi (0:ℝ), contourAxisPair n u).re =
        -8*(∫ u in Ioi (0:ℝ), axisR u*deriv (axisLegendreW n) u) := by
    have hm := integral_re hi
    change (∫ u in Ioi (0:ℝ), (contourAxisPair n u).re) =
      (∫ u in Ioi (0:ℝ), contourAxisPair n u).re at hm
    rw [← hm,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ hu => contourAxisPair_real n hu)
  have hB := congrArg Complex.im hC
  simp only [Complex.zero_im,Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,
    one_mul,zero_add,contour_bottom_im,hJ] at hB
  refine ⟨hRI,by linarith only [hB],?_⟩
  rw [profileXi,spatialFerrers_real_side]
  linear_combination -(profileFrequency n)^2*hB

end
end PersymmetricExtremals.Chains.SineContinuum
