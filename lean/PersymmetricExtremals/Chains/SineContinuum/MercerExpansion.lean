import PersymmetricExtremals.Chains.SineContinuum.MercerBasis
import PersymmetricExtremals.Chains.SineContinuum.GreenOperator

/-! Mercer Expansion.
Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion. The needed form is
proved here.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real MeasureTheory
open scoped InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace
set_option backward.isDefEq.respectTransparency true

/-- The identity `sineRealHilbertBasis j=ᵐ[volume] (fun x => √(SineJacobi.phi (T x))*upsilon j (T
x))`.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
theorem sineRealHilbertBasis_ae (j : ℕ) : sineRealHilbertBasis j=ᵐ[volume]
    (fun x => √(SineJacobi.phi (T x))*upsilon j (T x)) := by
  have ht := T_interval_measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (realLineWeight.weight_ac.ae_eq (sineHilbertBasis_ae j))
  rw [sineRealHilbertBasis_apply]
  filter_upwards [realLineUnitary_symm_ae (sineHilbertBasis j),ht] with x hu ht
  simp only [Function.comp_def] at ht
  rw [hu,ht]
  rfl

/-- The coefficient of the sine feature at `t` on the `j`-th Mercer vector is `√λ_j υ_j(t)`.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
theorem mercerVector_coefficient (j : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    inner ℝ (mercerVector j) (sineFeature t)=
      √(Continuum.referenceEigenvalue j)*upsilon j t := by
  have he := sineEvaluation_mercerVector j
  have ha : Continuum.rawEvaluation m (mercerVector j)=ᵐ[volume]
      (fun x => √(Continuum.referenceEigenvalue j)*√(SineJacobi.phi (T x))*upsilon j (T x)) := by
    have hv := Continuum.evaluationOperator_coe m_integrable (fun x => (m_positive x).le) (mercerVector j)
    change sineEvaluation (mercerVector j)=ᵐ[volume] _ at hv
    rw [he] at hv
    filter_upwards [hv,Lp.coeFn_smul √(Continuum.referenceEigenvalue j) (sineRealHilbertBasis j),
      sineRealHilbertBasis_ae j] with x hv hs hb
    rw [← hv,hs]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hb]
    ring
  have hc : Continuous (Continuum.rawEvaluation m (mercerVector j)) :=
    m_continuous.sqrt.mul (Continuum.feature_continuous.inner continuous_const)
  have hd : Continuous (fun x => √(Continuum.referenceEigenvalue j)*
      √(SineJacobi.phi (T x))*upsilon j (T x)) :=
    (continuous_const.mul n_continuous.sqrt).mul ((upsilon_continuous j).comp T_continuous)
  have h := congrFun ((hc.ae_eq_iff_eq volume hd).mp ha) (X t)
  simp only [Continuum.rawEvaluation,sqrt_m,n_X ht,T_X ht] at h
  rw [real_inner_comm (sineFeature t) (mercerVector j),sineFeature,real_inner_smul_left]
  have hp := SineJacobi.phi_pos ht
  apply mul_left_cancel₀ (sqrt_pos.mpr hp).ne'
  calc
    _ = SineJacobi.phi t*inner ℝ (Continuum.feature (X t)) (mercerVector j) := by
      rw [← mul_assoc,← pow_two,sq_sqrt hp.le]
    _ = _ := by rw [h]; ring

/-- The series identity `HasSum (fun j => upsilon j t*upsilon j s/mu j) (green
t s)`.

Source: Riesz and Sz.-Nagy, Functional Analysis, §98 — Mercer diagonal expansion.
-/
theorem green_mercer_hasSum {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasSum (fun j => upsilon j t*upsilon j s/mu j) (green t s) := by
  have h := (mercerHilbertBasis.hasSum_repr (sineFeature t)).mapL (innerSL ℝ (sineFeature s))
  have he (j : ℕ) : inner ℝ (sineFeature s)
      (mercerHilbertBasis.repr (sineFeature t) j • mercerHilbertBasis j)=
      2*(upsilon j t*upsilon j s/mu j) := by
    rw [mercerHilbertBasis.repr_apply_apply,mercerHilbertBasis_apply,
      real_inner_smul_right,mercerVector_coefficient j ht,
      real_inner_comm (mercerVector j) (sineFeature s),mercerVector_coefficient j hs]
    have hsq := sq_sqrt (Continuum.referenceEigenvalue_pos j).le
    have hm := mu_reference j
    rw [div_eq_mul_inv]
    calc
      _ = (√(Continuum.referenceEigenvalue j))^2*(upsilon j t*upsilon j s) := by ring
      _ = _ := by rw [hsq,hm]; ring
  change HasSum (fun j => inner ℝ (sineFeature s)
    (mercerHilbertBasis.repr (sineFeature t) j • mercerHilbertBasis j))
      (inner ℝ (sineFeature s) (sineFeature t)) at h
  simp only [he,sineFeature_inner hs ht] at h
  have hg : green s t=green t s := by simp only [green,min_comm s t,max_comm s t]
  rw [hg] at h
  convert h.mul_left (1/2:ℝ) using 1
  · funext j; ring
  · ring

end
end PersymmetricExtremals.Chains.SineContinuum
