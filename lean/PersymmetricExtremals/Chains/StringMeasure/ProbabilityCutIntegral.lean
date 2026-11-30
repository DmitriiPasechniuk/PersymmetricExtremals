import PersymmetricExtremals.Chains.StringMeasure.Quantile
import Mathlib.MeasureTheory.Integral.Prod

namespace PersymmetricExtremals.Chains.StringMeasure

open MeasureTheory Filter Function Set
open scoped ENNReal

noncomputable section

private theorem probabilityCut_mass {p t : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    (unitMeasure.restrict (Iic p)).real (Ioi t) = max 0 (p-t) := by
  have hset : ((Ioi t ∩ Iic p) ∩ Ioo (0:ℝ) 1) =ᵐ[(volume:Measure ℝ)] Ioc t p := by
    filter_upwards [Measure.ae_ne volume (1:ℝ)] with x hx
    apply propext
    simp only [mem_inter_iff,mem_Ioi,mem_Iic,mem_Ioo,mem_Ioc]
    exact ⟨And.left, fun h => ⟨h,ht.1.trans h.1,(h.2.trans hp.2).lt_of_ne hx⟩⟩
  rw [measureReal_def,Measure.restrict_apply measurableSet_Ioi,unitMeasure,
    Measure.restrict_apply (measurableSet_Ioi.inter measurableSet_Iic),measure_congr hset,
    Real.volume_Ioc,ENNReal.toReal_ofReal',max_comm]

/-- An integral of cumulative Stieltjes masses is the integral of the
positive part of the distance from the upper probability cut. -/
theorem integrate_probability_cuts (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ t ∂ν, t ∈ Ioo (0:ℝ) 1) {a : ℝ → ℝ} (ha : Integrable a ν)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    IntegrableOn (fun s => ∫ t in Iio s, a t ∂ν) (Iic p) unitMeasure ∧
      (∫ s in Iic p, (∫ t in Iio s, a t ∂ν) ∂unitMeasure) =
        ∫ t, max (0:ℝ) (p-t)*a t ∂ν := by
  let η := unitMeasure.restrict (Iic p)
  let g := {x : ℝ × ℝ | x.2 < x.1}.indicator (fun x => a x.2)
  have hg : Integrable g (η.prod ν) :=
    (ha.comp_snd η).indicator (measurableSet_lt measurable_snd measurable_fst)
  have hleft (s : ℝ) : (∫ t, g (s,t) ∂ν) = ∫ t in Iio s, a t ∂ν := by
    rw [← integral_indicator measurableSet_Iio]
    rfl
  have hright (t : ℝ) : (∫ s, g (s,t) ∂η) = η.real (Ioi t) * a t := by
    have he : (fun s => g (s,t)) = (Ioi t).indicator (fun _ => a t) := rfl
    rw [he,integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul]
  constructor
  · have h := hg.integral_prod_left
    change Integrable (fun s => ∫ t in Iio s, a t ∂ν) η
    simpa only [hleft] using h
  · change (∫ s, (∫ t in Iio s, a t ∂ν) ∂η) = _
    simp_rw [← hleft]
    rw [integral_integral_swap (f := fun s t => g (s,t)) hg]
    simp_rw [hright]
    apply integral_congr_ae
    filter_upwards [hν] with t ht
    rw [probabilityCut_mass hp ht]

end
end PersymmetricExtremals.Chains.StringMeasure
