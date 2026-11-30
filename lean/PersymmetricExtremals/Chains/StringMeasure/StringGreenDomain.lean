import PersymmetricExtremals.Chains.StringMeasure.StringGreenPrimitive
import PersymmetricExtremals.Chains.StringMeasure.StringGreenReproducing

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Interval

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem stringExpGreen_interval_sub (z a y : ℝ) :
    (∫ t in a..y, stringExpGreenSlope m hm hc z t) =
      stringExpGreen m hm hc y z-stringExpGreen m hm hc a z := by
  let D := stringExpGreenSlope m hm hc z
  have hI := stringExpGreenSlope_integrable m hm hc z
  obtain ⟨C,hC⟩ := stringExpGreen_is_primitive m hm hc z
  have h := intervalIntegral.integral_Iio_sub_Iio' (a := a) (b := y)
    hI.integrableOn hI.integrableOn
  rw [← integral_Iic_eq_integral_Iio,← integral_Iic_eq_integral_Iio] at h
  rw [hC y,hC a,← h]
  change (∫ t in Iic y, D t)-(∫ t in Iic a, D t) =
    (C+∫ t in Iic y, D t)-(C+∫ t in Iic a, D t)
  ring

theorem stringExpGreen_locallyAC (z a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun y => stringExpGreen m hm hc y z) a b := by
  let G (y : ℝ) := stringExpGreen m hm hc y z
  have hI := stringExpGreenSlope_integrable m hm hc z
  have hIab := hI.intervalIntegrable (a := a) (b := b)
  have hP := hIab.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hC : AbsolutelyContinuousOnInterval (fun _ : ℝ => G a) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => G a)).contDiffOn.absolutelyContinuousOnInterval
  refine (hC.fun_add hP).congr ?_
  intro y _
  change G a+(∫ t in a..y, stringExpGreenSlope m hm hc z t) = G y
  rw [stringExpGreen_interval_sub]
  change G a+(G y-G a) = G y
  ring

theorem stringExpGreen_deriv_memLp (z : ℝ) :
    MemLp (deriv fun y => stringExpGreen m hm hc y z) 2 volume := by
  apply (memLp_congr_ae ?_).1 (stringExpGreenSlope_memLp m hm hc z 2)
  filter_upwards [Measure.ae_ne volume z] with y hy
  exact (stringExpGreen_derivative m hm hc z hy).deriv.symm

private theorem stringDensity_zero_on_null
    {s : Set ℝ} (hs : MeasurableSet s) (hμ : stringMeasure m hm hc s = 0) :
    stringDensity m hm hc =ᵐ[volume.restrict s] 0 := by
  rw [stringMeasure,withDensity_apply _ hs] at hμ
  have h := (lintegral_eq_zero_iff (stringDensity_measurable m hm hc).ennreal_ofReal).1 hμ
  filter_upwards [h] with y hy
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hy) (stringDensity_nonneg m hm hc y)

theorem stringExpGreenSlope_zero_outside (z : ℝ)
    (hz : cdf (stringMeasure m hm hc) z ∈ Ioo (0:ℝ) 1) (y : ℝ)
    (hy : cdf (stringMeasure m hm hc) y = 0 ∨ cdf (stringMeasure m hm hc) y = 1) :
    stringExpGreenSlope m hm hc z y = 0 := by
  let μ := stringMeasure m hm hc
  let V := stringGreenDoubleDerivative m hm hc z
  have hμ : μ (Iic y) = ENNReal.ofReal (cdf μ y) := (ofReal_cdf μ y).symm
  have hV (s : Set ℝ) (hs : MeasurableSet s) (hn : μ s = 0) : (∫ t in s, V t) = 0 := by
    have he : V =ᵐ[volume.restrict s] (fun _ => 0) := by
      filter_upwards [stringDensity_zero_on_null m hm hc hs hn] with t ht
      change stringDensity m hm hc t = 0 at ht
      unfold V stringGreenDoubleDerivative
      rw [ht,mul_zero,zero_mul]
    rw [integral_congr_ae he,integral_zero]
  have h := (stringGreenSlope_cumulative m hm hc z).1 y
  rcases hy with hy | hy
  · have hn : μ (Iic y) = 0 := by rw [hμ,hy,ENNReal.ofReal_zero]
    have hzy : ¬ z < y := by
      intro hzy
      have hF := (monotone_cdf μ) hzy.le
      rw [hy] at hF
      exact hz.1.not_ge hF
    rw [h,ite_eq_right hzy,sub_zero]
    exact hV _ measurableSet_Iic hn
  · have hn : μ (Iic y)ᶜ = 0 := by
      rw [measure_compl measurableSet_Iic (measure_ne_top μ _),hμ,hy,
        ENNReal.ofReal_one,measure_univ,tsub_self]
    have hzy : z < y := by
      by_contra hyz
      have hF := (monotone_cdf μ) (le_of_not_gt hyz)
      rw [hy] at hF
      exact hz.2.not_ge hF
    have hS := integral_add_compl (s := Iic y) measurableSet_Iic
      (stringGreenDoubleDerivative_integrable m hm hc z)
    rw [hV _ measurableSet_Iic.compl hn,add_zero,(stringGreenSlope_cumulative m hm hc z).2] at hS
    rw [h,ite_eq_left hzy]
    change (∫ t in Iic y, V t)-1 = 0
    rw [hS,sub_self]

theorem stringExpGreen_constant_end (z : ℝ)
    (hz : cdf (stringMeasure m hm hc) z ∈ Ioo (0:ℝ) 1)
    {a b : ℝ} (hab : a ≤ b)
    (hEnd : (cdf (stringMeasure m hm hc) a = 0 ∧ cdf (stringMeasure m hm hc) b = 0) ∨
      (cdf (stringMeasure m hm hc) a = 1 ∧ cdf (stringMeasure m hm hc) b = 1)) :
    stringExpGreen m hm hc a z = stringExpGreen m hm hc b z := by
  have h := stringExpGreen_interval_sub m hm hc z a b
  rw [intervalIntegral.integral_of_le hab] at h
  have he : stringExpGreenSlope m hm hc z =ᵐ[volume.restrict (Ioc a b)] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    apply stringExpGreenSlope_zero_outside m hm hc z hz
    have hL := (monotone_cdf (stringMeasure m hm hc)) hy.1.le
    have hR := (monotone_cdf (stringMeasure m hm hc)) hy.2
    rcases hEnd with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl (le_antisymm (hR.trans_eq hb) (ha.symm.trans_le hL))
    · exact Or.inr (le_antisymm (hR.trans_eq hb) (ha.symm.trans_le hL))
  rw [integral_congr_ae he,integral_zero] at h
  exact sub_eq_zero.1 h.symm |>.symm

/-- The same free end condition holds at both boundary points of the support
hull by continuity of the Green kernel in its source. -/
theorem stringExpGreen_constant_end_hull {z : ℝ}
    (hz : z ∈ closure {t | cdf (stringMeasure m hm hc) t ∈ Ioo (0:ℝ) 1})
    {a b : ℝ} (hab : a ≤ b)
    (hEnd : (cdf (stringMeasure m hm hc) a = 0 ∧ cdf (stringMeasure m hm hc) b = 0) ∨
      (cdf (stringMeasure m hm hc) a = 1 ∧ cdf (stringMeasure m hm hc) b = 1)) :
    stringExpGreen m hm hc a z = stringExpGreen m hm hc b z := by
  have hsymm (x y : ℝ) : stringExpGreen m hm hc x y = stringExpGreen m hm hc y x := by
    unfold stringExpGreen
    rw [min_comm x y,max_comm x y]
  have hcont (x : ℝ) : Continuous (fun t => stringExpGreen m hm hc x t) := by
    simp_rw [hsymm x]
    exact stringExpGreen_continuous m hm hc x
  refine (closure_minimal ?_ (isClosed_eq (hcont a) (hcont b))) hz
  intro t ht
  exact stringExpGreen_constant_end m hm hc t ht hab hEnd

end
end PersymmetricExtremals.Chains.StringMeasure
