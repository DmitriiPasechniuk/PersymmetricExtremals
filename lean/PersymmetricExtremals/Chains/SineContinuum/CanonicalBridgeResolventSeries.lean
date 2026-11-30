import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeLegendreCut
import PersymmetricExtremals.Chains.SineContinuum.CanonicalString

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum StringMeasure MeasureTheory Real Set
open scoped InnerProductSpace

noncomputable section

private theorem exists_sineParameter_eq (p : UnitPoint) : ∃ t ∈ Ioo (0:ℝ) 1, sineParameter t=p := by
  obtain ⟨t,ht,hp⟩ := sineCoordinate_surjective (Ioo_subset_Icc_self p.property)
  have hOpen : t ∈ Ioo (0:ℝ) 1 := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · rw [sineCoordinate_zero] at hp
      linarith only [p.property.1,hp]
    · rw [sineCoordinate_one] at hp
      linarith only [p.property.2,hp]
    · exact h
  exact ⟨t,hOpen,(sineParameter_eq_coordinate t).trans hp⟩

/-- The normalized Legendre resolvent diagonal, obtained from the Mercer
  expansion of the conjugate Green operator in the sine coordinate. -/
theorem canonicalBridgeDiagonal_legendre_series (p : UnitPoint) :
    HasSum (fun j : ℕ => legendre j (1-2*(p:ℝ))^2/(2*(j:ℝ)+1))
      (bridgeDiagonal canonicalBridgeMeasure (1/4) p) := by
  obtain ⟨t,ht,hp⟩ := exists_sineParameter_eq p
  have hSin : 0<sin (π*t) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 pi_pos)
  have hz : cos (π*t)=1-2*(p:ℝ) := by
    have h := (sineParameter_eq_coordinate t).symm.trans hp
    unfold sineCoordinate at h
    linarith only [h]
  let c := π/(2*sin (π*t))
  have hSum := (canonicalGreen_series ht ht).mul_left c
  have hTerm (j : ℕ) : c*((1/2)*referenceEigenvalue j*upsilon j t*upsilon j t) =
      legendre j (1-2*(p:ℝ))^2/(2*(j:ℝ)+1) := by
    have hOdd : 0<2*(j:ℝ)+1 := by positivity
    have hMode : 0≤π*((j:ℝ)+1/2)*sin (π*t) := by positivity
    rw [mul_assoc ((1/2)*referenceEigenvalue j), ← pow_two,canonical_mode_formula,hz,
      mul_pow,sq_sqrt hMode,referenceEigenvalue]
    unfold c
    field_simp [pi_ne_zero,hSin.ne',hOdd.ne']
    ring
  simp_rw [hTerm] at hSum
  have hD := sineDensity_eq_green ht
  unfold sineDensity at hD
  rw [hp] at hD
  have hGreen : green t t = sin (π*t)*hypergeometricF p*hypergeometricF (1-p)/2 := by linarith only [hD]
  have hTarget : c*green t t=bridgeDiagonal canonicalBridgeMeasure (1/4) p := by
    rw [hGreen,spatialCanonicalDiagonal]
    unfold c
    field_simp [hSin.ne']
    ring
  rwa [hTarget] at hSum

/-- The resolvent has eigenvalue `((j(j+1) + 1/4)⁻¹)` on the normalized
  Legendre mode `√(j+1/2) Pⱼ`. This is its convergent diagonal expansion. -/
theorem canonicalLegendre_resolvent_diagonal (p : UnitPoint) :
    HasSum (fun j : ℕ => ((j:ℝ)+1/2)*legendre j (1-2*(p:ℝ))^2/
      ((j:ℝ)*(j+1)+1/4)) (2*bridgeDiagonal canonicalBridgeMeasure (1/4) p) := by
  have h := (canonicalBridgeDiagonal_legendre_series p).mul_left 2
  convert h using 1
  ext j
  have hj : 0<2*(j:ℝ)+1 := by positivity
  have hq : 0<(j:ℝ)*(j+1)+1/4 := by positivity
  field_simp [hj.ne',hq.ne']
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
