import PersymmetricExtremals.Chains.SineContinuum.SpatialContourLegendre

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter Polynomial
open scoped Topology
noncomputable section

/-- On a regular Neumann point the analytic extension agrees with the defining expression
in an open neighbourhood, which also identifies its complex derivative. -/
theorem spatialContourZ_eventuallyEq_neumann (n : ℕ) {θ : ℂ} (hθ : θ∈spatialContourClosedStrip)
    (hC : Complex.cos θ∈legendreCutDomain) :
    spatialContourZ n =ᶠ[𝓝 θ] fun z => Complex.sin z*complexLegendreQ n (Complex.cos z)^2 := by
  have h := Complex.mem_slitPlane_iff.mp (complexLegendreRatio_inSlit hC)
  have hIm := spatialContourNeumannRatio_im_nonneg hθ
  have hp : 0<(spatialContourNeumannRatio θ).re ∨ 0<(spatialContourNeumannRatio θ).im :=
    h.imp id (fun hi => lt_of_le_of_ne hIm hi.symm)
  have hc : ContinuousAt spatialContourNeumannRatio θ := by
    unfold spatialContourNeumannRatio
    exact (Complex.continuous_cos.continuousAt.add continuousAt_const).div
      (Complex.continuous_cos.continuousAt.sub continuousAt_const)
      (sub_ne_zero.mpr (spatialContour_cos_ne_one hθ))
  have hN : ∀ᶠ z in 𝓝 θ, 0<(spatialContourNeumannRatio z).re ∨ 0<(spatialContourNeumannRatio z).im := by
    rcases hp with hR|hI
    · have hR' : ContinuousAt (fun z => (spatialContourNeumannRatio z).re) θ :=
        Complex.continuous_re.continuousAt.comp hc
      exact (hR'.eventually_mem (Ioi_mem_nhds hR)).mono (fun _ hv => Or.inl hv)
    · have hI' : ContinuousAt (fun z => (spatialContourNeumannRatio z).im) θ :=
        Complex.continuous_im.continuousAt.comp hc
      exact (hI'.eventually_mem (Ioi_mem_nhds hI)).mono (fun _ hv => Or.inr hv)
  have hD : ∀ᶠ z in 𝓝 θ, Complex.cos z∈legendreCutDomain :=
    Complex.continuous_cos.continuousAt (legendreCutDomain_isOpen.mem_nhds hC)
  filter_upwards [hN,hD] with z hz hzC
  have hR : spatialContourNeumannRatio z≠0 := by
    rintro h
    have hR := hz
    rw [h] at hR
    simp at hR
  rw [spatialContourZ,spatialContourQ,spatialContourNeumannLog,
    spatialContour_rotatedLog_eq_log (hz.imp id le_of_lt) hR,
    complexLegendreQ_logarithm n hzC]
  rfl

theorem spatialContourZDerivative_neumann (n : ℕ) {θ : ℂ} (hθ : θ∈spatialContourClosedStrip)
    (hC : Complex.cos θ∈legendreCutDomain) :
    spatialContourZDerivative n θ =
      Complex.cos θ*complexLegendreQ n (Complex.cos θ)^2 -
        2*Complex.sin θ^2*complexLegendreQ n (Complex.cos θ)*
          deriv (complexLegendreQ n) (Complex.cos θ) := by
  have hq := ((complexLegendreQ_analytic n _ hC).differentiableAt.hasDerivAt).comp θ
    (Complex.hasDerivAt_cos θ)
  have h := (Complex.hasDerivAt_sin θ).mul (hq.pow 2)
  rw [spatialContourZDerivative,(spatialContourZ_eventuallyEq_neumann n hθ hC).deriv_eq]
  have hs : HasDerivAt (fun z => Complex.sin z*complexLegendreQ n (Complex.cos z)^2) _ θ := h
  rw [hs.deriv]
  simp only [Nat.cast_two,show 2-1=1 by decide,pow_one,Pi.pow_apply,Function.comp_apply]
  ring

theorem spatialContourNeumannLog_hasDerivAt {θ : ℂ} (hθ : θ∈spatialContourClosedStrip) :
    HasDerivAt spatialContourNeumannLog (-(2:ℂ)/Complex.sin θ) θ := by
  have hn := spatialContour_cos_ne_one hθ
  have hm := spatialContour_cos_ne_neg_one hθ
  have hp : Complex.cos θ+1≠0 := fun h => hm (by linear_combination h)
  have sr : Complex.sin θ≠0 := spatialContour_sin_ne_zero hθ
  have hi := spatialContourNeumannRotated_inSlit hθ
  have hC := Complex.hasDerivAt_cos θ
  have hr := (hC.add_const 1).div (hC.sub_const 1) (sub_ne_zero.mpr hn)
  have hr' : HasDerivAt spatialContourNeumannRatio (2*Complex.sin θ/(Complex.cos θ-1)^2) θ := by
    apply hr.congr_deriv
    ring
  have h := ((Complex.hasDerivAt_log hi).comp θ (hr'.const_mul (-I))).add_const ((Real.pi/2:ℝ)*I)
  apply h.congr_deriv
  unfold spatialContourNeumannRatio
  field_simp [hn,hm,hp,sr,Complex.I_ne_zero,sub_ne_zero.mpr hn]
  linear_combination Complex.sin_sq_add_cos_sq θ

/-- An exact formula with the two endpoint poles of the logarithmic derivative cancelled. -/
theorem spatialContourZDerivative_logarithmic (n : ℕ) {θ : ℂ}
    (hθ : θ∈spatialContourClosedStrip) :
    spatialContourZDerivative n θ =
      Complex.cos θ*spatialContourQ n θ^2-2*spatialContourQ n θ*
        (Complex.sin θ^2*((1/2:ℂ)*((legendrePolynomial n).map Complex.ofRealHom).derivative.eval
          (Complex.cos θ)*spatialContourNeumannLog θ -
          ((legendreLogRemainder n).map Complex.ofRealHom).derivative.eval (Complex.cos θ))+
          complexLegendre n (Complex.cos θ)) := by
  have hCos := Complex.hasDerivAt_cos θ
  have hP := (((legendrePolynomial n).map Complex.ofRealHom).hasDerivAt (Complex.cos θ)).comp θ hCos
  have hR := (((legendreLogRemainder n).map Complex.ofRealHom).hasDerivAt (Complex.cos θ)).comp θ hCos
  have hQ := ((hP.const_mul (1/2:ℂ)).mul (spatialContourNeumannLog_hasDerivAt hθ)).sub hR
  have h := (Complex.hasDerivAt_sin θ).mul (hQ.pow 2)
  have hZ : HasDerivAt (spatialContourZ n) _ θ := h
  rw [spatialContourZDerivative,hZ.deriv]
  simp only [Nat.cast_two,show 2-1=1 by decide,pow_one,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,
    Function.comp_apply]
  have hs := spatialContour_sin_ne_zero hθ
  unfold spatialContourQ complexLegendre
  field_simp [hs]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
