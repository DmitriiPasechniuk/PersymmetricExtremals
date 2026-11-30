import PersymmetricExtremals.Chains.SineContinuum.SpatialContourPhi

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set
open scoped ComplexConjugate

noncomputable section

private theorem contourParameter_conj (θ : ℂ) :
    spatialContourParameter (conj θ)=conj (spatialContourParameter θ) := by
  unfold spatialContourParameter
  rw [Complex.cos_conj,map_div₀,map_sub,map_one,map_ofNat]

/-- The separate Schwarz reflection and half-period reflection identities
  at points in the open strip, where both elliptic parameters avoid the cut. -/
theorem spatialContourPhi_open_symmetries {θ : ℂ}
    (hθ : θ∈Ioo (0:ℝ) Real.pi ×ℂ Ioi (0:ℝ)) :
    spatialContourPhi ((Real.pi:ℂ)-θ)=spatialContourPhi θ ∧
      spatialContourPhi (conj θ)=conj (spatialContourPhi θ) := by
  let p := spatialContourParameter θ
  have hIm : 0<p.im := by
    have hS := Real.sin_pos_of_pos_of_lt_pi hθ.1.1 hθ.1.2
    have hT := Real.sinh_pos_iff.mpr hθ.2
    unfold p spatialContourParameter
    rw [Complex.div_im,Complex.sub_im,Complex.one_im,spatialContour_cos_im]
    simp [Complex.normSq]
    positivity
  have hp : p∈ellipticEulerDomain := Or.inr hIm.ne'
  have hq : 1-p∈ellipticEulerDomain := Or.inr (by simpa using hIm.ne')
  have hC : spatialContourPhi (conj θ)=conj (spatialContourPhi θ) := by
    unfold spatialContourPhi
    rw [Complex.sin_conj,contourParameter_conj]
    change conj (Complex.sin θ)*complexEllipticFUpper (conj p)*complexEllipticF (1-conj p)=
      conj (Complex.sin θ*complexEllipticFUpper p*complexEllipticF (1-p))
    rw [show 1-conj p=conj (1-p) by simp,complexEllipticF_conj hq,complexEllipticFUpper_eq hp]
    simp only [complexEllipticFUpper,conj_conj,map_mul]
  refine ⟨?_,hC⟩
  have h := spatialContourPhi_reflect (conj θ)
  rw [conj_conj,hC,conj_conj] at h
  exact h

end
end PersymmetricExtremals.Chains.SineContinuum
