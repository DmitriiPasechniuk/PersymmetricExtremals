import PersymmetricExtremals.Chains.SineContinuum.CanonicalOperator
import PersymmetricExtremals.Chains.SineContinuum.FrobeniusEquation
import PersymmetricExtremals.Chains.GroundState.NormalizedSolutions
import Mathlib.MeasureTheory.Measure.OpenPos

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum GroundState Sobolev MeasureTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem canonical_coupling : coupling canonicalDensity = π^2 / 4 := by
  rw [coupling, canonicalDensity_eigenvalue, referenceEigenvalue_eq]
  norm_num
  field_simp [pi_ne_zero]

/-- The normalized full-line ground state, common to the left and right normalizations. -/
def canonicalGround (x : ℝ) : ℝ := sqrt (sin (π * T x) / sineDensity (T x))

theorem canonicalGround_X {t : ℝ} (ht : t ∈ Ioo 0 1) :
    canonicalGround (X t) = sqrt (sin (π * t) / sineDensity t) := by
  rw [canonicalGround, T_X ht]

theorem sin_interior_pos {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < sin (π * t) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
    (by nlinarith [mul_lt_mul_of_pos_left ht.2 pi_pos])

theorem canonicalGround_pos (x : ℝ) : 0 < canonicalGround x := by
  exact sqrt_pos.mpr (div_pos (sin_interior_pos (T_mem x))
    ((sineDensity_eq_phi (T_mem x)).symm ▸ SineJacobi.phi_pos (T_mem x)))

theorem canonicalGround_continuous : Continuous canonicalGround := by
  let h : ℝ → ℝ := fun x => sqrt (sin (π * T x) / n x)
  have hh : Continuous h := ((continuous_sin.comp (T_continuous.const_mul π)).div
    n_continuous (fun x => (n_positive x).ne')).sqrt
  apply hh.congr
  intro x
  change sqrt (sin (π * T x) / n x) = canonicalGround x
  rw [canonicalGround, sineDensity_eq_phi (T_mem x)]
  rfl

private theorem firstMode_formula (t : ℝ) :
    upsilon 0 t = sqrt (π/2) * sqrt (sin (π * t)) := by
  norm_num [upsilon, Operators.SineJacobi.profileWeight, legendre, shifted, Polynomial.shiftedLegendre,
    div_eq_mul_inv]

theorem canonicalGroundVector_ae :
    canonicalUnitary (sineHilbertBasis 0) =ᵐ[canonicalDensity.measure]
      fun x => sqrt (π/2) * canonicalGround x := by
  have h := canonicalWeight.weight_ac.ae_eq
    (T_interval_measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (realLineWeight.weight_ac.ae_eq (sineHilbertBasis_ae 0)))
  filter_upwards [canonicalUnitary_ae (sineHilbertBasis 0), h] with x hx hbx
  change (sineHilbertBasis 0) (T_interval x) = upsilon 0 (T x) at hbx
  rw [hx, hbx, firstMode_formula, canonicalGround]
  rw [sqrt_div (sin_interior_pos (T_mem x)).le, ← mul_div_assoc]

theorem canonicalGround_eigen :
    canonicalDensity.kernel (canonicalUnitary (sineHilbertBasis 0)) =
      referenceEigenvalue 0 • canonicalUnitary (sineHilbertBasis 0) := by
  rw [canonicalUnitary_kernel, twice_greenOperator_basis, map_smul]

theorem canonicalGround_equation : SolvesGroundEquation canonicalDensity canonicalGround := by
  let μ := referenceEigenvalue 0
  let c := sqrt (π / 2)
  let f := canonicalUnitary (sineHilbertBasis 0)
  let u := fun x => c * canonicalGround x
  let j := fun x => canonicalDensity.value x * u x / μ
  have hμ : μ ≠ 0 := (referenceEigenvalue_pos _).ne'
  have hc : c ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have hu : Continuous u := canonicalGround_continuous.const_mul c
  have hfu : f =ᵐ[canonicalDensity.measure] u := canonicalGroundVector_ae
  have hm := canonicalDensity.measurable.ennreal_ofReal
  have hfinite : ∀ᵐ x : ℝ ∂volume, ENNReal.ofReal (canonicalDensity.value x) < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hI : Integrable u canonicalDensity.measure :=
    ((Lp.memLp f).integrable (by norm_num)).congr hfu
  have hJ0 := (integrable_withDensity_iff_integrable_smul' hm hfinite).mp hI
  simp only [ENNReal.toReal_ofReal (canonicalDensity.nonneg _), smul_eq_mul] at hJ0
  have hj : Integrable j := hJ0.div_const μ
  have hkernel := canonicalDensity.kernel_ae f
  have hEig : canonicalDensity.kernel f = μ • f := canonicalGround_eigen
  rw [hEig] at hkernel
  have huconvolution : u =ᵐ[canonicalDensity.measure] packingRep (convolution j) := by
    filter_upwards [hfu, hkernel, Lp.coeFn_smul μ f] with x hx hk hs
    rw [convolution_rep hj]
    change (μ • f : canonicalDensity.space) x = _ at hk
    change (μ • f : canonicalDensity.space) x = μ * f x at hs
    have hx' : μ * u x = ∫ y, exp (-|x-y|) * f y ∂canonicalDensity.measure := by
      rw [← hx, ← hs, hk]
    simp_rw [j, ← mul_div_assoc, integral_div]
    apply (eq_div_iff hμ).2
    calc
      u x * μ = μ * u x := mul_comm _ _
      _ = ∫ y, exp (-|x-y|) * f y ∂canonicalDensity.measure := hx'
      _ = ∫ y, exp (-|x-y|) * (canonicalDensity.value y * u y) := by
        change (∫ y, exp (-|x-y|) * f y ∂volume.withDensity
          (fun y => ENNReal.ofReal (canonicalDensity.value y))) = _
        rw [integral_withDensity_eq_integral_toReal_smul hm hfinite]
        apply integral_congr_ae
        filter_upwards [canonicalWeight.base_ac.ae_eq hfu] with y hy
        rw [hy, ENNReal.toReal_ofReal (canonicalDensity.nonneg y), smul_eq_mul]
        ring
  have huEq : u = packingRep (convolution j) :=
    MeasureTheory.Measure.eq_of_ae_eq (canonicalWeight.base_ac.ae_eq huconvolution) hu
      (continuous_const.mul (H1.continuous_rep _))
  have hsol : SolvesGroundEquation canonicalDensity u := by
    refine ⟨convolutionSlope j, ?_, convolutionSlope_locallyAC hj, ?_⟩
    · intro x
      rw [huEq]
      exact convolution_hasDerivAt hj x
    · filter_upwards [convolution_second_derivative_ae hj] with x hx
      rw [← huEq] at hx
      convert hx using 1
      unfold j coupling
      rw [canonicalDensity_eigenvalue]
      change (1 - 2/μ * canonicalDensity.value x) * u x =
        u x - 2 * (canonicalDensity.value x * u x / μ)
      ring
  convert equation_div hsol c using 1
  funext x
  change canonicalGround x = c * canonicalGround x / c
  rw [mul_div_cancel_left₀ _ hc]

private theorem T_atBot : Tendsto T atBot (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_order.2 ⟨fun _ ha => Eventually.of_forall (fun x => ha.trans (T_mem x).1), ?_⟩,
    Eventually.of_forall (fun x => (T_mem x).1)⟩
  intro a ha
  let t := min a 1 / 2
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [t]; positivity,
    by dsimp [t]; linarith [min_le_right a (1 : ℝ)]⟩
  have hta : t < a := by dsimp [t]; linarith [min_le_left a (1 : ℝ)]
  filter_upwards [eventually_le_atBot (X t)] with x hx
  apply (show T x ≤ t from ?_).trans_lt hta
  by_contra! h
  have hh := X_strictMono ht (T_mem x) h
  rw [X_T] at hh
  exact (not_lt_of_ge hx) hh

private theorem T_neg (x : ℝ) : T (-x) = 1 - T x := by
  calc
    T (-x) = T (X (1 - T x)) := by rw [X_reflect, X_T]
    _ = 1 - T x := T_X (reflect_mem (T_mem x))

theorem l_F {t : ℝ} (ht : t ∈ Ioo 0 1) :
    l t = sqrt (sin (π * t)) * hypergeometricF (sineParameter t) := by
  have hp := sineParameter_mem ht
  rw [l_formula]
  change (2 / π) * sqrt (sin (π * t)) * Chains.SineJacobi.ellipticK (sineParameter t) = _
  rw [ellipticK_parameter_eq_F hp.1.le hp.2]
  field_simp [pi_ne_zero]

theorem r_F {t : ℝ} (ht : t ∈ Ioo 0 1) :
    r t = sqrt (sin (π * t)) * hypergeometricF (1 - sineParameter t) := by
  rw [r, l_F (reflect_mem ht), sineParameter_reflect,
    show π * (1 - t) = π - π * t by ring, sin_pi_sub]

private theorem canonicalGround_left_point (x : ℝ) :
    canonicalGround x * exp (-x) = (hypergeometricF (sineParameter (T x)))⁻¹ := by
  let t := T x
  have ht := T_mem x
  have hl := (l_positive ht).ne'
  have hr := (r_positive ht).ne'
  have hs := sin_interior_pos ht
  have hp : 0 < sineDensity t := (sineDensity_eq_phi ht).symm ▸ SineJacobi.phi_pos ht
  have hx := X_T x
  change X t = x at hx
  have hexp : exp (-x) = sqrt (l t / r t)⁻¹ := by
    rw [← hx, X_log_ratio ht, show -(1 / 2 * log (l t / r t)) = (-log (l t / r t))/2 by ring,
      exp_half, exp_neg, exp_log (div_pos (l_positive ht) (r_positive ht))]
  change sqrt (sin (π * t) / sineDensity t) * exp (-x) = _
  rw [hexp]
  rw [← sqrt_mul (div_nonneg hs.le hp.le), sineDensity_eq_phi ht, phi_product]
  have h : sin (π*t) / (l t * r t) * (l t / r t)⁻¹ = sin (π*t) / (l t)^2 := by
    dsimp [t]
    field_simp [hl, hr]
  rw [h, sqrt_div hs.le, sqrt_sq (l_positive ht).le, l_F ht]
  field_simp [(sqrt_pos.mpr hs).ne']

theorem canonicalGround_left_limit :
    Tendsto (fun x => canonicalGround x * exp (-x)) atBot (𝓝 1) := by
  have hs : Tendsto sineParameter (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous sineParameter := by unfold sineParameter; fun_prop
    have hzero : sineParameter 0 = 0 := by simp [sineParameter]
    simpa only [hzero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have h0 : hypergeometricF 0 = 1 := ordinaryHypergeometric_zero _ _ _
  have hf : Tendsto hypergeometricF (𝓝 (0 : ℝ)) (𝓝 1) := by
    rw [← h0]
    exact (F_derivative_series (p := 0) (by norm_num)).continuousAt
  have h := (hf.comp (hs.comp (T_atBot.mono_right nhdsWithin_le_nhds))).inv₀ (by norm_num)
  simpa only [inv_one, Function.comp_def, ← canonicalGround_left_point] using h

theorem canonicalGround_right_limit :
    Tendsto (fun x => canonicalGround x * exp x) atTop (𝓝 1) := by
  have h := canonicalGround_left_limit.comp tendsto_neg_atTop_atBot
  apply h.congr'
  exact Eventually.of_forall fun x => by
    simp only [Function.comp_def, neg_neg, canonicalGround, T_neg, sineDensity, sineParameter_reflect,
      show π * (1 - T x) = π - π * T x by ring, sin_pi_sub, sub_sub_cancel]
    ring_nf

end
end PersymmetricExtremals.Chains.SineContinuum
