import PersymmetricExtremals.Chains.SineContinuum.CanonicalFormKernel
import PersymmetricExtremals.Chains.SineContinuum.HypergeometricEndpoint
import PersymmetricExtremals.Chains.SineContinuum.RealLineCoordinate

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

/-- Solutions of the canonical equation `(w² f')' = f/4` on the open unit interval. -/
def CanonicalFormSolution (f : ℝ → ℝ) : Prop :=
  ∀ p ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f p ∧
    HasDerivAt (fun s => spatialWeight s ^ 2 * deriv f s) (f p / 4) p

/-- The weighted Wronskian of two functions. -/
def canonicalFormBracket (f g : ℝ → ℝ) (p : ℝ) : ℝ :=
  spatialWeight p ^ 2 * deriv f p * g p - f p * (spatialWeight p ^ 2 * deriv g p)

theorem canonicalFormBracket_hasDerivAt {f g : ℝ → ℝ} (hf : CanonicalFormSolution f)
    (hg : CanonicalFormSolution g) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (canonicalFormBracket f g) 0 p := by
  have hE : canonicalFormBracket f g = fun s =>
      (spatialWeight s ^ 2 * deriv f s) * g s - f s * (spatialWeight s ^ 2 * deriv g s) := by
    funext s
    unfold canonicalFormBracket
    ring
  rw [hE]
  convert ((hf p hp).2.mul (hg p hp).1.hasDerivAt).sub
    ((hf p hp).1.hasDerivAt.mul (hg p hp).2) using 1
  ring

private theorem canonicalFormBracket_const_lt {f g : ℝ → ℝ} (hf : CanonicalFormSolution f)
    (hg : CanonicalFormSolution g) {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hpq : p < q) : canonicalFormBracket f g p = canonicalFormBracket f g q := by
  have hsub : Icc p q ⊆ Ioo (0:ℝ) 1 := fun x hx => ⟨hp.1.trans_le hx.1, hx.2.trans_lt hq.2⟩
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (canonicalFormBracket f g) (fun _ => 0) hpq
    (fun x hx => (canonicalFormBracket_hasDerivAt hf hg (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => canonicalFormBracket_hasDerivAt hf hg (hsub (Ioo_subset_Icc_self hx)))
  have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
  have h := (eq_div_iff hne).mp hc
  linarith only [h]

/-- The weighted Wronskian of two solutions is constant. -/
theorem canonicalFormBracket_const {f g : ℝ → ℝ} (hf : CanonicalFormSolution f)
    (hg : CanonicalFormSolution g) {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    canonicalFormBracket f g p = canonicalFormBracket f g q := by
  rcases lt_trichotomy p q with h | h | h
  · exact canonicalFormBracket_const_lt hf hg hp hq h
  · rw [h]
  · exact (canonicalFormBracket_const_lt hf hg hq hp h).symm

theorem canonicalFormSolution_regular : CanonicalFormSolution hypergeometricF :=
  fun _ hp => ⟨(regularSolution.hasDerivAt_value _ hp).differentiableAt,
    (spatialHypergeometric_divergence hp).1⟩

theorem canonicalFormSolution_reflected :
    CanonicalFormSolution (fun p => hypergeometricF (1 - p)) := by
  intro p hp
  refine ⟨?_, (spatialHypergeometric_divergence hp).2⟩
  exact ((regularSolution.hasDerivAt_value _ (reflect_mem hp)).differentiableAt).comp p
    ((differentiableAt_const _).sub differentiableAt_id)

/-- Every solution is a combination of the two principal solutions. -/
theorem canonicalFormSolution_decomposition {f : ℝ → ℝ} (hf : CanonicalFormSolution f) :
    ∃ a b : ℝ, ∀ p ∈ Ioo (0:ℝ) 1,
      f p = a * hypergeometricF p + b * hypergeometricF (1 - p) := by
  have hF := canonicalFormSolution_regular
  have hG := canonicalFormSolution_reflected
  have hh : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨π * canonicalFormBracket f (fun t => hypergeometricF (1 - t)) (1/2),
    π * canonicalFormBracket hypergeometricF f (1/2), ?_⟩
  intro p hp
  have E1 := canonicalFormBracket_const hf hG hp hh
  have E2 := canonicalFormBracket_const hF hf hp hh
  have E3 : π * (spatialWeight p ^ 2 * (deriv hypergeometricF p * hypergeometricF (1 - p) -
      hypergeometricF p * deriv (fun t => hypergeometricF (1 - t)) p)) = 1 := by
    have hW := canonicalForm_weighted_wronskian hp
    rw [spatialHypergeometric_reflected_derivative hp]
    rw [show spatialWeight p ^ 2 * (deriv hypergeometricF p * hypergeometricF (1 - p) -
      hypergeometricF p * -deriv hypergeometricF (1 - p)) = 1/π by rw [← hW]; ring]
    field_simp [pi_pos.ne']
  rw [← E1, ← E2]
  unfold canonicalFormBracket
  linear_combination -(f p) * E3

/-- The reflected regular branch grows without bound at the left endpoint. -/
theorem hypergeometricF_reflect_tendsto_atTop :
    Tendsto (fun p => hypergeometricF (1 - p)) (𝓝[>] (0:ℝ)) atTop := by
  obtain ⟨δ, hδ, C, hC, h⟩ := hypergeometricF_endpoint_log
  have hL : Tendsto (fun p : ℝ => (1/π) * (log 16 + -log p) + -C) (𝓝[>] (0:ℝ)) atTop := by
    apply tendsto_atTop_add_const_right
    apply Tendsto.const_mul_atTop (by positivity : (0:ℝ) < 1/π)
    exact tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  refine tendsto_atTop_mono' _ ?_ hL
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with p hp
  have hb := h p ⟨hp.1, hp.2.trans_le (min_le_left _ _)⟩
  have hl := abs_log_mul_self_lt p hp.1 (hp.2.le.trans (min_le_right _ _))
  rw [abs_mul, abs_of_pos hp.1] at hl
  have hlog : log (16 / p) = log 16 + -log p := by
    rw [Real.log_div (by norm_num) hp.1.ne']
    ring
  have hCp : C * p * |log p| ≤ C := by
    calc C * p * |log p| = C * (|log p| * p) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hl.le hC
      _ = C := mul_one C
  rw [hlog] at hb
  have := (abs_le.mp hb).1
  linarith only [this, hCp]

/-- The regular branch grows without bound at the right endpoint. -/
theorem hypergeometricF_tendsto_atTop_one :
    Tendsto hypergeometricF (𝓝[<] (1:ℝ)) atTop := by
  have h := hypergeometricF_reflect_tendsto_atTop.comp reflect_left
  refine h.congr (fun p => ?_)
  simp only [Function.comp_apply, sub_sub_cancel]

/-- The solution equal to one at the left endpoint is `F`. -/
theorem canonicalFormSolution_eq_left {f : ℝ → ℝ} (hf : CanonicalFormSolution f)
    (h0 : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 1)) :
    ∀ p ∈ Ioo (0:ℝ) 1, f p = hypergeometricF p := by
  obtain ⟨a, b, hab⟩ := canonicalFormSolution_decomposition hf
  have hev : ∀ᶠ p in 𝓝[>] (0:ℝ), p ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hF := canonicalForm_principal_endpoint_values.1
  have hb : b = 0 := by
    by_contra hb
    have hT : Tendsto (fun p => (f p - a * hypergeometricF p) / b) (𝓝[>] (0:ℝ))
        (𝓝 ((1 - a * 1) / b)) := (h0.sub (hF.const_mul a)).div_const b
    have hT' : Tendsto (fun p => hypergeometricF (1 - p)) (𝓝[>] (0:ℝ)) (𝓝 ((1 - a * 1) / b)) := by
      refine hT.congr' ?_
      filter_upwards [hev] with p hp
      rw [hab p hp]
      field_simp
      ring
    exact not_tendsto_nhds_of_tendsto_atTop hypergeometricF_reflect_tendsto_atTop _ hT'
  have ha : a = 1 := by
    have hT : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (a * 1)) := by
      refine (hF.const_mul a).congr' ?_
      filter_upwards [hev] with p hp
      rw [hab p hp, hb, zero_mul, add_zero]
    have := tendsto_nhds_unique hT h0
    linarith only [this]
  intro p hp
  rw [hab p hp, ha, hb]
  ring

/-- The solution equal to one at the right endpoint is `F(1-p)`. -/
theorem canonicalFormSolution_eq_right {f : ℝ → ℝ} (hf : CanonicalFormSolution f)
    (h1 : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 1)) :
    ∀ p ∈ Ioo (0:ℝ) 1, f p = hypergeometricF (1 - p) := by
  obtain ⟨a, b, hab⟩ := canonicalFormSolution_decomposition hf
  have hev : ∀ᶠ p in 𝓝[<] (1:ℝ), p ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hG := canonicalForm_principal_endpoint_values.2
  have ha : a = 0 := by
    by_contra ha
    have hT : Tendsto (fun p => (f p - b * hypergeometricF (1 - p)) / a) (𝓝[<] (1:ℝ))
        (𝓝 ((1 - b * 1) / a)) := (h1.sub (hG.const_mul b)).div_const a
    have hT' : Tendsto hypergeometricF (𝓝[<] (1:ℝ)) (𝓝 ((1 - b * 1) / a)) := by
      refine hT.congr' ?_
      filter_upwards [hev] with p hp
      rw [hab p hp]
      field_simp
      ring
    exact not_tendsto_nhds_of_tendsto_atTop hypergeometricF_tendsto_atTop_one _ hT'
  have hb : b = 1 := by
    have hT : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (b * 1)) := by
      refine (hG.const_mul b).congr' ?_
      filter_upwards [hev] with p hp
      rw [hab p hp, ha, zero_mul, zero_add]
    have := tendsto_nhds_unique hT h1
    linarith only [this]
  intro p hp
  rw [hab p hp, ha, hb]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
