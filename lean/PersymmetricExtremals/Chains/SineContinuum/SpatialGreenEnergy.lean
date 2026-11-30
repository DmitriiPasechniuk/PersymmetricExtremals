import PersymmetricExtremals.Chains.SineContinuum.SpatialGreenEndpoints
import PersymmetricExtremals.Chains.SineContinuum.SpatialQuadraticProfile

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory Filter StringMeasure
open scoped Interval Topology

noncomputable section

private theorem spatialIntegral_of_nonnegative_derivative {a b A B : ℝ} {f f' : ℝ → ℝ}
    (hab : a<b) (ha : Tendsto f (𝓝[>] a) (𝓝 A)) (hb : Tendsto f (𝓝[<] b) (𝓝 B))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Ioo a b, 0≤f' x) :
    IntervalIntegrable f' volume a b ∧ (∫ x in a..b, f' x) = B-A := by
  let g (x : ℝ) := if x=a then A else if x=b then B else f x
  have hEq : EqOn g f (Ioo a b) := fun x hx => by simp [g,hx.1.ne',hx.2.ne]
  have hD (x : ℝ) (hx : x∈Ioo a b) : HasDerivAt g (f' x) x :=
    (hd x hx).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hEq)
  have hA : g a = A := by simp [g]
  have hB : g b = B := by simp [g,hab.ne']
  have hC : ContinuousOn g (Icc a b) := by
    intro x hx
    rcases hx.1.eq_or_lt with h|h
    · subst x
      rw [← Ioc_insert_left hab.le,continuousWithinAt_insert_self]
      apply ContinuousWithinAt.mono _ Ioc_subset_Ioi_self
      change Tendsto g (𝓝[>] a) (𝓝 (g a))
      rw [hA]
      refine ha.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with x hx
      exact (hEq hx).symm
    · rcases hx.2.eq_or_lt with h'|h'
      · subst x
        rw [← Ico_insert_right hab.le,continuousWithinAt_insert_self]
        apply ContinuousWithinAt.mono _ Ico_subset_Iio_self
        change Tendsto g (𝓝[<] b) (𝓝 (g b))
        rw [hB]
        refine hb.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hab] with x hx
        exact (hEq hx).symm
      · exact (hD x ⟨h,h'⟩).continuousAt.continuousWithinAt
  have hI : IntervalIntegrable f' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hC hD hpos)
  refine ⟨hI,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hC hD hI,hB,hA]

private def spatialGreenBoundaryLeft (s : ℝ) : ℝ :=
  spatialZOne s*spatialDirichletGreen s s*(π*hypergeometricF s*spatialDirichletLeft (1-s))-
    (deriv spatialZOne s/2)*(spatialDirichletGreen s s)^2

private def spatialGreenBoundaryRight (s : ℝ) : ℝ :=
  spatialZOne s*spatialDirichletGreen s s*(-π*spatialDirichletLeft s*hypergeometricF (1-s))-
    (deriv spatialZOne s/2)*(spatialDirichletGreen s s)^2

private theorem spatialGreenBoundary_pole {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    Tendsto (spatialGreenBoundary s) (𝓝[<] s) (𝓝 (spatialGreenBoundaryLeft s)) ∧
    Tendsto (spatialGreenBoundary s) (𝓝[>] s) (𝓝 (spatialGreenBoundaryRight s)) := by
  have hZ := (spatialZOne_differentiableAt hs).continuousAt.tendsto
  have hG := (((spatialDirichletGreen_continuousOn hs) s ⟨hs.1.le,hs.2.le⟩).continuousAt
    (Icc_mem_nhds hs.1 hs.2)).tendsto
  have hZ' := (spatialZOne_second_derivative hs).continuousAt.tendsto
  have h := spatialDirichletGreen_jump hs
  exact ⟨(((hZ.mono_left nhdsWithin_le_nhds).mul (hG.mono_left nhdsWithin_le_nhds)).mul h.1).sub
      (((hZ'.mono_left nhdsWithin_le_nhds).div_const 2).mul ((hG.mono_left nhdsWithin_le_nhds).pow 2)),
    (((hZ.mono_left nhdsWithin_le_nhds).mul (hG.mono_left nhdsWithin_le_nhds)).mul h.2.1).sub
      (((hZ'.mono_left nhdsWithin_le_nhds).div_const 2).mul ((hG.mono_left nhdsWithin_le_nhds).pow 2))⟩

private theorem spatialGreenBoundary_pole_sub {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    spatialGreenBoundaryLeft s-spatialGreenBoundaryRight s = spatialZOne s*spatialDirichletGreen s s := by
  have h := (spatialDirichletGreen_jump hs).2.2
  unfold spatialGreenBoundaryLeft spatialGreenBoundaryRight
  linear_combination -(spatialZOne s*spatialDirichletGreen s s)*h

private theorem spatialGreenEnergy_integrable_branch {s a b : ℝ} (hs : s∈Ioo (0:ℝ) 1)
    (hab : a≤b) (hsub : Ioo a b ⊆ Ioo 0 1 \ {s})
    (hf : IntervalIntegrable (fun p => spatialZOne p*(deriv (spatialDirichletGreen s) p)^2-
      spatialGreenCorrection p*(spatialDirichletGreen s p)^2) volume a b) :
    IntervalIntegrable (fun p => spatialZOne p*(deriv (spatialDirichletGreen s) p)^2) volume a b := by
  have hcont : ContinuousOn (fun p => spatialZOne p*(deriv (spatialDirichletGreen s) p)^2) (Ioo a b) := by
    intro p hp
    obtain ⟨h,hn⟩ := hsub hp
    apply ContinuousAt.continuousWithinAt
    exact (spatialZOne_differentiableAt h).continuousAt.mul
      ((spatialDirichletGreen_second hs h (by simpa only [mem_singleton_iff] using hn)).continuousAt.pow 2)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,integrableOn_Ioc_iff_integrableOn_Ioo]
  have hi := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf).mono_set Ioo_subset_Ioc_self
  refine hi.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  obtain ⟨h,_⟩ := hsub hp
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (spatialZOne_nonneg h) (sq_nonneg _))]
  have hc : spatialGreenCorrection p*(spatialDirichletGreen s p)^2≤0 :=
    mul_nonpos_of_nonpos_of_nonneg (spatialGreenCorrection_neg h).le (sq_nonneg _)
  linarith

/-- The weighted Green identity, with all integrals shown finite on the open interval. -/
theorem spatialGreenEnergy_identity {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    IntegrableOn (fun p => spatialZOne p*(deriv (spatialDirichletGreen s) p)^2) (Ioo 0 1) volume ∧
    IntegrableOn (fun p => spatialGreenCorrection p*(spatialDirichletGreen s p)^2) (Ioo 0 1) volume ∧
    (∫ p in Ioo (0:ℝ) 1, spatialZOne p*(deriv (spatialDirichletGreen s) p)^2) =
      spatialZOne s*spatialDirichletGreen s s+
        ∫ p in Ioo (0:ℝ) 1, spatialGreenCorrection p*(spatialDirichletGreen s p)^2 := by
  let E (p : ℝ) := spatialZOne p*(deriv (spatialDirichletGreen s) p)^2
  let C (p : ℝ) := spatialGreenCorrection p*(spatialDirichletGreen s p)^2
  have hpos (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) : 0≤E p-C p :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (spatialGreenCorrection_neg hp).le (sq_nonneg _)).trans
      (mul_nonneg (spatialZOne_nonneg hp) (sq_nonneg _)))
  have hPol := spatialGreenBoundary_pole hs
  have hL := spatialIntegral_of_nonnegative_derivative hs.1 (spatialGreenBoundary_left_endpoint hs) hPol.1
    (fun _ hp => spatialGreenBoundary_hasDerivAt hs ⟨hp.1,hp.2.trans hs.2⟩ hp.2.ne)
    (fun p hp => hpos p ⟨hp.1,hp.2.trans hs.2⟩)
  have hR := spatialIntegral_of_nonnegative_derivative hs.2 hPol.2 (spatialGreenBoundary_right_endpoint hs)
    (fun _ hp => spatialGreenBoundary_hasDerivAt hs ⟨hs.1.trans hp.1,hp.2⟩ hp.1.ne')
    (fun p hp => hpos p ⟨hs.1.trans hp.1,hp.2⟩)
  have hIL := spatialGreenEnergy_integrable_branch hs hs.1.le
    (fun _ hp => ⟨⟨hp.1,hp.2.trans hs.2⟩,hp.2.ne⟩) hL.1
  have hIR := spatialGreenEnergy_integrable_branch hs hs.2.le
    (fun _ hp => ⟨⟨hs.1.trans hp.1,hp.2⟩,hp.1.ne'⟩) hR.1
  have hIE : IntervalIntegrable E volume 0 1 := hIL.trans hIR
  have hIJ : IntervalIntegrable (fun p => E p-C p) volume 0 1 := hL.1.trans hR.1
  have hIC : IntervalIntegrable C volume 0 1 := by
    have he : C = fun p => E p-(E p-C p) := funext fun p => (sub_sub_cancel (E p) (C p)).symm
    rw [he]
    exact hIE.sub hIJ
  refine ⟨hIE.1.mono_set Ioo_subset_Ioc_self,hIC.1.mono_set Ioo_subset_Ioc_self,?_⟩
  have hJ : (∫ p in (0:ℝ)..1, E p-C p) = spatialZOne s*spatialDirichletGreen s s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hL.1 hR.1,hL.2,hR.2,sub_zero,zero_sub,
      ← sub_eq_add_neg,spatialGreenBoundary_pole_sub hs]
  rw [intervalIntegral.integral_sub hIE hIC] at hJ
  change (∫ p in Ioo (0:ℝ) 1, E p)=spatialZOne s*spatialDirichletGreen s s+∫ p in Ioo (0:ℝ) 1, C p
  simp only [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at hJ
  linarith

theorem spatialQuadraticProfile_le_ZOne (s : UnitPoint) : spatialQuadraticProfile s ≤ spatialZOne s := by
  have hI := (spatialGreenEnergy_identity s.property).2.2
  have hw := bridgeWeight_pos s.property
  have hZ := spatialZOne_nonneg s.property
  have hC : (∫ p in Ioo (0:ℝ) 1, spatialGreenCorrection p*(spatialDirichletGreen s p)^2) ≤ 0 :=
    integral_nonpos_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun _ hp =>
      mul_nonpos_of_nonpos_of_nonneg (spatialGreenCorrection_neg hp).le (sq_nonneg _))
  have hG := mul_le_mul_of_nonneg_left (spatialDirichletGreen_diagonal_le s.property) hZ
  have hsquare : bridgeWeight s^2=(s:ℝ)*(1-s) :=
    sq_sqrt (mul_nonneg s.property.1.le (sub_nonneg.mpr s.property.2.le))
  have hB : bridgeWeight s^2*spatialQuadraticProfile s≤bridgeWeight s^2*spatialZOne s := by
    rw [spatialQuadraticProfile_eq_green,hI,hsquare,mul_comm ((s:ℝ)*(1-s))]
    linarith
  by_contra! hb
  exact (not_lt_of_ge hB) (mul_lt_mul_of_pos_left hb (sq_pos_of_pos hw))

end
end PersymmetricExtremals.Chains.SineContinuum
