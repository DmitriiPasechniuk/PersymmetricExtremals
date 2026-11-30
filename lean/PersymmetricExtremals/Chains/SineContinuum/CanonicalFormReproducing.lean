import PersymmetricExtremals.Chains.SineContinuum.CanonicalFormKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace PersymmetricExtremals.Chains.SineContinuum

open MeasureTheory Set Filter Real
open scoped Interval Topology NNReal

noncomputable section

private theorem form_memLp_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Ioo a b)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove
  refine MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) M ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with p hp
  exact hM (mem_image_of_mem (fun x => ‖f x‖) (Ioo_subset_Icc_self hp))

private theorem canonicalForm_arm_integrable {g A D B : ℝ → ℝ} {a b : ℝ}
    (hg : CanonicalQuadraticDomain g) (hsub : Ioo a b ⊆ Ioo (0:ℝ) 1)
    (hD : ContinuousOn D (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hA : EqOn A (fun p => spatialWeight p * D p) (Ioo a b)) :
    IntegrableOn (fun p => deriv g p * A p + g p * B p) (Ioo a b) := by
  have hμ : volume.restrict (Ioo a b) ≤ volume.restrict (Ioo (0:ℝ) 1) :=
    Measure.restrict_mono hsub le_rfl
  have hLg := (hg.weightedDerivative.mono_measure hμ).integrable_mul
    (form_memLp_of_continuousOn hD)
  have hRg := (hg.function.mono_measure hμ).integrable_mul
    (form_memLp_of_continuousOn hB)
  refine (hLg.add hRg).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))]
    with p hp
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [hA hp]
  ring

private theorem canonicalForm_regular_parameter {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    ContinuousOn hypergeometricF (Icc 0 q) ∧
    ContinuousOn (fun p => hypergeometricF (1-p)) (Icc q 1) ∧
    ContinuousOn (fun p => spatialWeight p*regularSolution.firstDerivative p) (Icc 0 q) ∧
    ContinuousOn (fun p => -(spatialWeight p*regularSolution.firstDerivative (1-p))) (Icc q 1) := by
  have hL : Icc 0 q ⊆ Ico (0:ℝ) 1 := fun _ hp => ⟨hp.1,hp.2.trans_lt hq.2⟩
  have hR : MapsTo (fun p : ℝ => 1-p) (Icc q 1) (Ico (0:ℝ) 1) :=
    fun p hp => ⟨sub_nonneg.mpr hp.2,sub_lt_self _ (hq.1.trans_le hp.1)⟩
  have hSub : Continuous (fun p : ℝ => 1-p) := continuous_const.sub continuous_id
  have hW : Continuous spatialWeight := by unfold spatialWeight; fun_prop
  exact ⟨spatialRegular_continuousOn.mono hL,
    spatialRegular_continuousOn.comp hSub.continuousOn hR,
    hW.continuousOn.mul (spatialRegularFirst_continuousOn.mono hL),
    (hW.continuousOn.mul (spatialRegularFirst_continuousOn.comp hSub.continuousOn hR)).neg⟩

private theorem canonicalForm_arm_integrals {g : ℝ → ℝ} (hg : CanonicalQuadraticDomain g)
    {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    let A := fun p => π * hypergeometricF (1-q) * spatialDirichletLeft p
    let B := fun p => -π * hypergeometricF q * spatialDirichletLeft (1-p)
    let L := fun p => deriv g p * A p + g p * (π * hypergeometricF (1-q) * hypergeometricF p / 4)
    let R := fun p => deriv g p * B p + g p * (π * hypergeometricF q * hypergeometricF (1-p) / 4)
    IntervalIntegrable L volume 0 q ∧ IntervalIntegrable R volume q 1 := by
  intro A B L R
  obtain ⟨hFL,hFR,hDL,hDR⟩ := canonicalForm_regular_parameter hq
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hq.1.le).mpr
    apply canonicalForm_arm_integrable hg (fun _ hp => ⟨hp.1,hp.2.trans hq.2⟩)
      (hDL.const_mul (π * hypergeometricF (1-q)))
      ((hFL.const_mul (π * hypergeometricF (1-q))).div_const 4)
    intro p hp
    have hx : 0 ≤ p*(1-p) := mul_nonneg hp.1.le (sub_nonneg.mpr (hp.2.trans hq.2).le)
    change π * hypergeometricF (1-q) * spatialDirichletLeft p =
      spatialWeight p * (π * hypergeometricF (1-q) *
        (spatialWeight p*regularSolution.firstDerivative p))
    rw [spatialDirichletLeft, ← sq_sqrt hx, show sqrt (p*(1-p)) = spatialWeight p from rfl]
    ring
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hq.2.le).mpr
    apply canonicalForm_arm_integrable hg (fun _ hp => ⟨hq.1.trans hp.1,hp.2⟩)
      (hDR.const_mul (π * hypergeometricF q))
      ((hFR.const_mul (π * hypergeometricF q)).div_const 4)
    intro p hp
    have hx : 0 ≤ p*(1-p) := mul_nonneg (hq.1.trans hp.1).le (sub_nonneg.mpr hp.2.le)
    change -π * hypergeometricF q * spatialDirichletLeft (1-p) =
      spatialWeight p * (π * hypergeometricF q *
        -(spatialWeight p*regularSolution.firstDerivative (1-p)))
    rw [spatialDirichletLeft, sub_sub_cancel, mul_comm (1-p) p, ← sq_sqrt hx,
      show sqrt (p*(1-p)) = spatialWeight p from rfl]
    ring

private theorem canonicalForm_arm_endpoints {g : ℝ → ℝ} (hg : CanonicalQuadraticDomain g)
    {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    let A := fun p => π * hypergeometricF (1-q) * spatialDirichletLeft p
    let B := fun p => -π * hypergeometricF q * spatialDirichletLeft (1-p)
    let L := fun p => deriv g p * A p + g p * (π * hypergeometricF (1-q) * hypergeometricF p / 4)
    let R := fun p => deriv g p * B p + g p * (π * hypergeometricF q * hypergeometricF (1-p) / 4)
    (∫ p in 0..q, L p) = g q * A q ∧ (∫ p in q..1, R p) = -g q * B q := by
  intro A B L R
  obtain ⟨hIL,hIR⟩ := canonicalForm_arm_integrals hg hq
  obtain ⟨hBndL,hBndR⟩ := canonicalForm_boundary_vanishes hg
  have hContL : ContinuousOn (fun a => ∫ p in a..q, L p) (Icc 0 q) := by
    have h := (intervalIntegrable_iff_integrableOn_Icc_of_le hq.1.le).mp hIL
    rw [← uIcc_of_le hq.1.le] at h ⊢
    exact intervalIntegral.continuousOn_primitive_interval_left h
  have hContR : ContinuousOn (fun b => ∫ p in q..b, R p) (Icc q 1) := by
    have h := (intervalIntegrable_iff_integrableOn_Icc_of_le hq.2.le).mp hIR
    rw [← uIcc_of_le hq.2.le] at h ⊢
    exact intervalIntegral.continuousOn_primitive_interval h
  have hFiltL : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 q] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hq.1) Ioo_subset_Icc_self))
  have hFiltR : 𝓝[<] (1:ℝ) ≤ 𝓝[Icc q 1] 1 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hq.2) Ioo_subset_Icc_self))
  have hEqL : (fun a => ∫ p in a..q, L p) =ᶠ[𝓝[>] (0:ℝ)]
      fun a => g q * A q - (π * hypergeometricF (1-q)) * (g a * spatialDirichletLeft a) := by
    filter_upwards [Ioo_mem_nhdsGT hq.1] with a ha
    have h := canonicalFormKernel_truncated_reproduces hg ⟨ha.1,ha.2.trans hq.2⟩ hq hq
    change (∫ p in a..q, L p) + (∫ p in q..q, R p) = g q - g a * A a + g q * B q at h
    rw [intervalIntegral.integral_same,add_zero] at h
    have hj : B q - A q = -1 := canonicalFormKernel_flux_jump hq
    rw [h]
    unfold A
    linear_combination g q * hj
  have hEqR : (fun b => ∫ p in q..b, R p) =ᶠ[𝓝[<] (1:ℝ)]
      fun b => (-π * hypergeometricF q) * (g b * spatialDirichletLeft (1-b)) - g q * B q := by
    filter_upwards [Ioo_mem_nhdsLT hq.2] with b hb
    have h := canonicalFormKernel_truncated_reproduces hg hq hq ⟨hq.1.trans hb.1,hb.2⟩
    change (∫ p in q..q, L p) + (∫ p in q..b, R p) = g q - g q * A q + g b * B b at h
    rw [intervalIntegral.integral_same,zero_add] at h
    have hj : B q - A q = -1 := canonicalFormKernel_flux_jump hq
    rw [h]
    unfold B
    linear_combination g q * hj
  constructor
  · apply tendsto_nhds_unique
      ((hContL 0 ⟨le_rfl,hq.1.le⟩).tendsto.mono_left hFiltL)
    apply (tendsto_congr' hEqL).mpr
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hBndL.const_mul _)
  · apply tendsto_nhds_unique
      ((hContR 1 ⟨hq.2.le,le_rfl⟩).tendsto.mono_left hFiltR)
    apply (tendsto_congr' hEqR).mpr
    have h := ((hBndR.const_mul (π * hypergeometricF q)).neg).sub
      (tendsto_const_nhds (x := g q * B q))
    simpa only [mul_zero, neg_zero, zero_sub, neg_mul] using h

/-- The bilinear form associated to the canonical quadratic energy. -/
def canonicalFormPairing (f g : ℝ → ℝ) : ℝ :=
  ∫ p in Ioo (0:ℝ) 1, spatialWeight p^2 * deriv f p * deriv g p + (1/4) * f p * g p

theorem canonicalFormPairing_self (f : ℝ → ℝ) :
    canonicalFormPairing f f = canonicalQuadratic f := by
  unfold canonicalFormPairing canonicalQuadratic
  apply setIntegral_congr_fun measurableSet_Ioo
  intro p _
  ring

/-- The canonical form paired with the explicit Green column evaluates
any test in the canonical form domain at its source. -/
theorem canonicalFormKernel_reproduces {g : ℝ → ℝ} (hg : CanonicalQuadraticDomain g)
    {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    canonicalFormPairing g (canonicalFormKernel q) = g q := by
  let A := fun p => π * hypergeometricF (1-q) * spatialDirichletLeft p
  let B := fun p => -π * hypergeometricF q * spatialDirichletLeft (1-p)
  let L := fun p => deriv g p * A p + g p * (π * hypergeometricF (1-q) * hypergeometricF p / 4)
  let R := fun p => deriv g p * B p + g p * (π * hypergeometricF q * hypergeometricF (1-p) / 4)
  let P := fun p => spatialWeight p^2 * deriv g p * deriv (canonicalFormKernel q) p +
    (1/4) * g p * canonicalFormKernel q p
  obtain ⟨hIL,hIR⟩ := canonicalForm_arm_integrals hg hq
  obtain ⟨hEL,hER⟩ := canonicalForm_arm_endpoints hg hq
  have hPL : P =ᵐ[volume.restrict (Ioo 0 q)] L := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with p hp
    have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hp.1,hp.2.trans hq.2⟩
    have hFlux := canonicalFormKernel_flux hq hp' hp.2.ne
    rw [spatialWeightedResidual,ite_eq_left hp.2.le] at hFlux
    unfold P L A
    rw [show spatialWeight p ^ 2 * deriv g p * deriv (canonicalFormKernel q) p =
        deriv g p * (spatialWeight p ^ 2 * deriv (canonicalFormKernel q) p) by ring,
      hFlux,canonicalFormKernel,min_eq_left hp.2.le,max_eq_right hp.2.le]
    ring
  have hPR : P =ᵐ[volume.restrict (Ioo q 1)] R := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with p hp
    have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hq.1.trans hp.1,hp.2⟩
    have hFlux := canonicalFormKernel_flux hq hp' hp.1.ne'
    rw [spatialWeightedResidual,ite_eq_right hp.1.not_ge] at hFlux
    unfold P R B
    rw [show spatialWeight p ^ 2 * deriv g p * deriv (canonicalFormKernel q) p =
        deriv g p * (spatialWeight p ^ 2 * deriv (canonicalFormKernel q) p) by ring,
      hFlux,canonicalFormKernel,min_eq_right hp.1.le,max_eq_left hp.1.le]
    ring
  have hIPL : IntervalIntegrable P volume 0 q :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hq.1.le).2
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hq.1.le).1 hIL).congr hPL.symm)
  have hIPR : IntegrableOn P (Ioo q 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hq.2.le).1 hIR).congr hPR.symm
  have hUnion : Ioc (0:ℝ) q ∪ Ioo q 1 = Ioo 0 1 := by
    ext p
    constructor
    · rintro (hp|hp)
      · exact ⟨hp.1,hp.2.trans_lt hq.2⟩
      · exact ⟨hq.1.trans hp.1,hp.2⟩
    · intro hp
      rcases le_or_gt p q with h|h
      · exact Or.inl ⟨hp.1,h⟩
      · exact Or.inr ⟨h,hp.2⟩
  have hSep : Disjoint (Ioc (0:ℝ) q) (Ioo q 1) :=
    Ioc_disjoint_Ioi_same.mono_right Ioo_subset_Ioi_self
  change (∫ p in Ioo (0:ℝ) 1, P p) = g q
  rw [← hUnion,setIntegral_union hSep measurableSet_Ioo
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq.1.le).1 hIPL) hIPR,
    integral_Ioc_eq_integral_Ioo,integral_congr_ae hPL,integral_congr_ae hPR,
    ← integral_Ioc_eq_integral_Ioo (f := L), ← intervalIntegral.integral_of_le hq.1.le,
    ← integral_Ioc_eq_integral_Ioo (f := R), ← intervalIntegral.integral_of_le hq.2.le]
  change (∫ p in 0..q, L p) = g q * A q at hEL
  change (∫ p in q..1, R p) = -g q * B q at hER
  rw [hEL,hER]
  have hJump : B q - A q = -1 := canonicalFormKernel_flux_jump hq
  linear_combination -g q * hJump

private theorem canonicalForm_scaled_regular_lipschitz (c : ℝ) {q : ℝ}
    (hq : q ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun p => c * hypergeometricF p) (Icc 0 q) := by
  have hD (p : ℝ) (hp : p ∈ Icc 0 q) :
      HasDerivAt (fun x => c*hypergeometricF x) (c*regularSolution.firstDerivative p) p := by
    have hNorm : ‖p‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg hp.1]; exact hp.2.trans_lt hq.2
    exact (F_derivative_series hNorm).const_mul c
  have hC : ContDiffOn ℝ 1 (fun p => c*hypergeometricF p) (Icc 0 q) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hq.1)]
    refine ⟨fun p hp => (hD p hp).differentiableAt.differentiableWithinAt, ?_⟩
    have h := (spatialRegularFirst_continuousOn.mono
      (fun p (hp : p ∈ Icc 0 q) => ⟨hp.1,hp.2.trans_lt hq.2⟩)).const_mul c
    exact h.congr (fun p hp => (hD p hp).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hq.1 p hp))
  exact hC.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc

private theorem canonicalForm_reflection_lipschitz :
    LipschitzWith 1 (fun p : ℝ => 1-p) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq, show 1-x-(1-y) = -(x-y) by ring, abs_neg, NNReal.coe_one, one_mul,
    le_refl]

private theorem canonicalFormKernel_lipschitz {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ≥0, LipschitzOnWith K (canonicalFormKernel q) (Icc 0 1) := by
  let L := fun p => π * hypergeometricF (1-q) * hypergeometricF (min p q)
  let R := fun p => π * hypergeometricF q * hypergeometricF (1-max p q)
  obtain ⟨K_L,hL⟩ := canonicalForm_scaled_regular_lipschitz (π * hypergeometricF (1-q)) hq
  obtain ⟨K_R,hR⟩ := canonicalForm_scaled_regular_lipschitz (π * hypergeometricF q) (reflect_mem hq)
  have hMin : MapsTo (fun p : ℝ => min p q) (Icc 0 1) (Icc 0 q) :=
    fun p hp => ⟨le_min hp.1 hq.1.le,min_le_right _ _⟩
  have hMax : MapsTo (fun p : ℝ => 1-max p q) (Icc 0 1) (Icc 0 (1-q)) :=
    fun p hp => ⟨sub_nonneg.mpr (max_le hp.2 hq.2.le),
      sub_le_sub_left (le_max_right _ _) 1⟩
  have hLipR : LipschitzWith 1 (fun p : ℝ => 1-max p q) := by
    change LipschitzWith 1 ((fun p : ℝ => 1-p) ∘ (fun p => max p q))
    have h := canonicalForm_reflection_lipschitz.comp (LipschitzWith.id.max_const q)
    rw [mul_one] at h
    exact h
  have hKL : LipschitzOnWith K_L L (Icc 0 1) := by
    change LipschitzOnWith K_L ((fun p => π * hypergeometricF (1-q) * hypergeometricF p) ∘
      (fun p => min p q)) (Icc 0 1)
    have h := hL.comp (LipschitzWith.id.min_const q).lipschitzOnWith hMin
    rw [mul_one] at h
    exact h
  have hKR : LipschitzOnWith K_R R (Icc 0 1) := by
    change LipschitzOnWith K_R ((fun p => π * hypergeometricF q * hypergeometricF p) ∘
      (fun p => 1-max p q)) (Icc 0 1)
    simpa only [mul_one] using hR.comp hLipR.lipschitzOnWith hMax
  have hK (p : ℝ) :
      canonicalFormKernel q p = L p + R p - π*hypergeometricF q*hypergeometricF (1-q) := by
    rcases le_total p q with hp|hp
    · simp only [canonicalFormKernel,L,R,min_eq_left hp,max_eq_right hp]
      ring
    · simp only [canonicalFormKernel,L,R,min_eq_right hp,max_eq_left hp]
      ring
  refine ⟨K_L+K_R,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  calc
    dist (canonicalFormKernel q x) (canonicalFormKernel q y) ≤ dist (L x) (L y) + dist (R x) (R y) := by
      rw [hK x,hK y]
      simp only [Real.dist_eq]
      rw [show L x+R x-π*hypergeometricF q*hypergeometricF (1-q) -
        (L y+R y-π*hypergeometricF q*hypergeometricF (1-q)) =
          (L x-L y)+(R x-R y) by ring]
      exact abs_add_le _ _
    _ ≤ (K_L:ℝ)*dist x y+(K_R:ℝ)*dist x y :=
      add_le_add (hKL.dist_le_mul x hx y hy) (hKR.dist_le_mul x hx y hy)
    _ = ((K_L+K_R : ℝ≥0):ℝ)*dist x y := by rw [NNReal.coe_add, add_mul]

private theorem canonicalForm_local_energy {f D : ℝ → ℝ} {a b : ℝ}
    (hD : ContinuousOn D (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (h : ∀ p ∈ Ioo a b, HasDerivAt f (D p) p) :
    IntegrableOn (fun p => spatialWeight p^2 * (deriv f p)^2 + (1/4) * (f p)^2) (Ioo a b) := by
  have hw : Continuous spatialWeight := by unfold spatialWeight; fun_prop
  have hI : ContinuousOn (fun p => spatialWeight p^2 * (D p)^2 + (1/4) * (f p)^2) (Icc a b) :=
    ((hw.continuousOn.pow 2).mul (hD.pow 2)).add ((hf.pow 2).const_mul _)
  refine ((hI.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))] with p hp
  simp only [(h p hp).deriv]

/-- On each segment ending at its regular endpoint, the appropriate branch
is absolutely continuous and has finite energy for the canonical form. -/
theorem canonicalForm_principal_local {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    let F := hypergeometricF
    let R := fun p => hypergeometricF (1-p)
    AbsolutelyContinuousOnInterval F 0 q ∧
    IntegrableOn (fun p => spatialWeight p^2 * (deriv F p)^2 + (1/4) * (F p)^2) (Ioo 0 q) ∧
    AbsolutelyContinuousOnInterval R q 1 ∧
    IntegrableOn (fun p => spatialWeight p^2 * (deriv R p)^2 + (1/4) * (R p)^2) (Ioo q 1) := by
  intro F R
  have hL : Icc 0 q ⊆ Ico (0:ℝ) 1 := fun _ hp => ⟨hp.1,hp.2.trans_lt hq.2⟩
  have hR : MapsTo (fun p : ℝ => 1-p) (Icc q 1) (Ico (0:ℝ) 1) :=
    fun p hp => ⟨sub_nonneg.mpr hp.2, sub_lt_self _ (hq.1.trans_le hp.1)⟩
  obtain ⟨K_L,hFL⟩ := canonicalForm_scaled_regular_lipschitz 1 hq
  obtain ⟨K_R,hFR⟩ := canonicalForm_scaled_regular_lipschitz 1 (reflect_mem hq)
  have hFR' := hFR.comp canonicalForm_reflection_lipschitz.lipschitzOnWith
    (show MapsTo (fun p : ℝ => 1-p) (Icc q 1) (Icc 0 (1-q)) from
      fun p hp => ⟨sub_nonneg.mpr hp.2,sub_le_sub_left hp.1 1⟩)
  have hFR'' : LipschitzOnWith K_R (fun p => hypergeometricF (1-p)) (Icc q 1) := by
    simpa only [Function.comp_def, mul_one, one_mul] using hFR'
  refine ⟨?_,?_,?_,?_⟩
  · rw [← uIcc_of_le hq.1.le] at hFL
    simpa only [one_mul] using hFL.absolutelyContinuousOnInterval
  · exact canonicalForm_local_energy (spatialRegularFirst_continuousOn.mono hL)
      (spatialRegular_continuousOn.mono hL)
      (fun p hp => regularSolution.hasDerivAt_value p ⟨hp.1,hp.2.trans hq.2⟩)
  · rw [← uIcc_of_le hq.2.le] at hFR''
    exact hFR''.absolutelyContinuousOnInterval
  · have hC : Continuous (fun p : ℝ => 1-p) := continuous_const.sub continuous_id
    refine canonicalForm_local_energy
      (D := fun p => -regularSolution.firstDerivative (1-p))
      (spatialRegularFirst_continuousOn.comp hC.continuousOn hR).neg
      (spatialRegular_continuousOn.comp hC.continuousOn hR) ?_
    intro p hp
    have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hq.1.trans hp.1,hp.2⟩
    have h := (regularSolution.hasDerivAt_value (1-p) (reflect_mem hp')).comp p
        ((hasDerivAt_id p).const_sub 1)
    rw [mul_neg_one] at h
    exact h

/-- The explicit Green column lies in the form domain. -/
theorem canonicalFormKernel_domain {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    CanonicalQuadraticDomain (canonicalFormKernel q) := by
  obtain ⟨K,hK⟩ := canonicalFormKernel_lipschitz hq
  refine ⟨?_,?_,form_memLp_of_continuousOn hK.continuousOn⟩
  · intro a ha b hb
    apply (hK.mono ?_).absolutelyContinuousOnInterval
    exact uIcc_subset_Icc (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
  · have hW : Measurable spatialWeight := by unfold spatialWeight; fun_prop
    refine MemLp.of_bound (hW.mul (measurable_deriv _)).aestronglyMeasurable K ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
      with p hp
    have hw₀ : 0 ≤ spatialWeight p := sqrt_nonneg _
    have hw₁ : spatialWeight p ≤ 1 := by
      unfold spatialWeight
      apply sqrt_le_iff.mpr
      exact ⟨by norm_num, by nlinarith [sq_nonneg (p-1/2)]⟩
    rw [norm_mul, Real.norm_of_nonneg hw₀]
    have hd := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hp.1 hp.2) hK
    exact (mul_le_mul_of_nonneg_left hd hw₀).trans (by simpa using mul_le_mul_of_nonneg_right hw₁ K.coe_nonneg)

end
end PersymmetricExtremals.Chains.SineContinuum
