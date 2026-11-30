import PersymmetricExtremals.Chains.SineContinuum.LegendreFormProof
import PersymmetricExtremals.Chains.SineContinuum.CanonicalSection

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set Filter
open scoped Topology
noncomputable section

private def sinRoot (t : ℝ) : ℝ := sqrt (sin (π*t))

private def sinRootFirst (t : ℝ) : ℝ := π*cos (π*t)/(2*sinRoot t)

private def sinRootSecond (t : ℝ) : ℝ :=
  -π^2*sin (π*t)/(2*sinRoot t) - π^2*cos (π*t)^2/(4*sinRoot t^3)

private theorem angular_mem_of_scaled {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    π*t ∈ Ioo (0 : ℝ) π := by
  exact ⟨mul_pos pi_pos ht.1, by simpa using mul_lt_mul_of_pos_left ht.2 pi_pos⟩

private theorem scale_hasDerivAt (t : ℝ) : HasDerivAt (fun x => π*x) π t := by
  simpa using (hasDerivAt_id t).const_mul π

private theorem sinRoot_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < sinRoot t :=
  sqrt_pos.mpr (sin_pos_of_pos_of_lt_pi (angular_mem_of_scaled ht).1 (angular_mem_of_scaled ht).2)

private theorem sinRoot_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt sinRoot (sinRootFirst t) t := by
  have h := (hasDerivAt_sin (π*t)).comp t (scale_hasDerivAt t)
  have hs := (sin_pos_of_pos_of_lt_pi (angular_mem_of_scaled ht).1
    (angular_mem_of_scaled ht).2).ne'
  have h' := h.sqrt hs
  change HasDerivAt sinRoot _ t at h'
  apply h'.congr_deriv
  simp only [sinRootFirst, sinRoot, Function.comp_apply]
  ring

private theorem sinRootFirst_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt sinRootFirst (sinRootSecond t) t := by
  have ha := sinRoot_pos ht
  have hc := ((hasDerivAt_cos (π*t)).comp t (scale_hasDerivAt t)).const_mul π
  have h := hc.div ((sinRoot_hasDerivAt ht).const_mul 2)
    (mul_ne_zero (by norm_num) ha.ne')
  change HasDerivAt sinRootFirst _ t at h
  apply h.congr_deriv
  simp only [sinRootFirst, sinRootSecond, Function.comp_apply]
  field_simp [ha.ne']
  ring

/-- The weighted differential expression conjugated by the angular scale and
the square root of its sine weight. -/
theorem canonical_legendre_conjugation {ψ : ℝ → ℝ}
    (hψ : DifferentiableOn ℝ ψ (Ioo (0 : ℝ) π))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hψ' : DifferentiableAt ℝ (deriv ψ) (π*t)) :
    canonicalDifferential (fun x => sqrt (sin (π*x))*ψ (π*x)) t =
      π^2 / sqrt (sin (π*t)) *
        (-deriv (fun s => sin s*deriv ψ s) (π*t) + (1/4)*sin (π*t)*ψ (π*t)) := by
  have hmode (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => ψ (π*x)) (π*deriv ψ (π*x)) x := by
    have h := angular_mem_of_scaled hx
    have hd := (hψ _ h).differentiableAt (Ioo_mem_nhds h.1 h.2)
    have hh := hd.hasDerivAt.comp x (scale_hasDerivAt x)
    change HasDerivAt (fun x => ψ (π*x)) _ x at hh
    exact hh.congr_deriv (mul_comm _ _)
  have hmode' : HasDerivAt (fun x => π*deriv ψ (π*x))
      (π^2*deriv (deriv ψ) (π*t)) t := by
    have hh := (hψ'.hasDerivAt.comp t (scale_hasDerivAt t)).const_mul π
    change HasDerivAt (fun x => π*deriv ψ (π*x)) _ t at hh
    apply hh.congr_deriv
    ring
  let u : ℝ → ℝ := fun x => sinRoot x * ψ (π*x)
  have he : deriv u =ᶠ[𝓝 t] fun x =>
      sinRootFirst x * ψ (π*x) + sinRoot x * (π*deriv ψ (π*x)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact ((sinRoot_hasDerivAt hx).mul (hmode x hx)).deriv
  have hu := (((sinRootFirst_hasDerivAt ht).mul (hmode t ht)).add
    ((sinRoot_hasDerivAt ht).mul hmode')).congr_of_eventuallyEq he
  have hFlux := ((hasDerivAt_sin (π*t)).mul hψ'.hasDerivAt).deriv
  change deriv (fun s => sin s*deriv ψ s) (π*t) = _ at hFlux
  have ha := sinRoot_pos ht
  have hsin := sin_pos_of_pos_of_lt_pi (angular_mem_of_scaled ht).1 (angular_mem_of_scaled ht).2
  have hs : sin (π*t) = sinRoot t ^ 2 := (sq_sqrt hsin.le).symm
  have hc : cos (π*t)^2 = 1-sinRoot t^4 := by
    have h := sin_sq_add_cos_sq (π*t)
    rw [hs] at h
    nlinarith only [h]
  change canonicalDifferential u t =
    π^2/sinRoot t * (-deriv (fun s => sin s*deriv ψ s) (π*t) + (1/4)*sin (π*t)*ψ (π*t))
  rw [canonicalDifferential, hu.deriv, hFlux]
  simp only [u, sinRootSecond, sinRootFirst]
  rw [hc, hs]
  field_simp [ha.ne']
  ring

end
end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
