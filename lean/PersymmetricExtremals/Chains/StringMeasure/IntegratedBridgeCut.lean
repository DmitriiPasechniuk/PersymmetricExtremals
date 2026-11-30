import PersymmetricExtremals.Chains.StringMeasure.ProbabilityCutIntegral
import PersymmetricExtremals.Chains.StringMeasure.StringPrimitiveBounds

namespace PersymmetricExtremals.Chains.StringMeasure

open MeasureTheory Filter Function Set
open scoped ENNReal

noncomputable section

def bridgeLinearCut (p t : ℝ) : ℝ := t-(if p<t then 1 else 0)

theorem bridgeLinearCut_abs_le_one (p : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |bridgeLinearCut p t| ≤ 1 := by
  unfold bridgeLinearCut
  split_ifs <;> exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩

private theorem probability_left_rectangle {p t : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    (unitMeasure.restrict (Iic p)).real (Iio t) = min p t := by
  have hset : ((Iio t ∩ Iic p) ∩ Ioo (0:ℝ) 1) =ᵐ[(volume:Measure ℝ)] Ioc 0 (min p t) := by
    filter_upwards [Measure.ae_ne volume t] with x hx
    apply propext
    simp only [mem_inter_iff,mem_Iio,mem_Iic,mem_Ioo,mem_Ioc,le_min_iff]
    refine ⟨fun h => ⟨h.2.1,h.1.2,h.1.1.le⟩,fun h => ?_⟩
    exact ⟨⟨h.2.2.lt_of_ne hx,h.2.1⟩,h.1,h.2.2.trans_lt ht.2⟩
  rw [measureReal_def,Measure.restrict_apply measurableSet_Iio,unitMeasure,
    Measure.restrict_apply (measurableSet_Iio.inter measurableSet_Iic),measure_congr hset,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (le_min hp.1 ht.1.le)]

theorem integral_bridgeLinearCut (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ t ∂ν, t ∈ Ioo (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Integrable f ν) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    (∫ s in Iic p, (∫ t, bridgeLinearCut s t*f t ∂ν) ∂unitMeasure) =
      -(∫ t, (min p t-p*t)*f t ∂ν) := by
  let η := unitMeasure.restrict (Iic p)
  let k (s t : ℝ) := bridgeLinearCut s t*f t
  have hb : Measurable (fun q : ℝ × ℝ => bridgeLinearCut q.1 q.2) := by
    unfold bridgeLinearCut
    exact measurable_snd.sub <| measurable_const.ite (measurableSet_lt measurable_fst measurable_snd)
      measurable_const
  have hM : ∀ᵐ q ∂η.prod ν, q.2 ∈ Ioo (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := η) (ν := ν)).ae hν
  have hK : Integrable (fun q => k q.1 q.2) (η.prod ν) := by
    apply (hf.comp_snd η).bdd_mul hb.aestronglyMeasurable
    filter_upwards [hM] with q hq
    rw [Real.norm_eq_abs]
    exact bridgeLinearCut_abs_le_one q.1 (Ioo_subset_Icc_self hq)
  rw [integral_integral_swap (f := k) hK,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hν] with t ht
  have hk : (fun s => k s t) = fun s => (t-(Iio t).indicator (fun _ => (1:ℝ)) s)*f t := by
    funext s
    simp only [k,bridgeLinearCut,indicator_apply,mem_Iio]
  rw [hk,integral_mul_const,integral_sub (integrable_const _)
    ((integrable_const _).indicator measurableSet_Iio),integral_const,
    integral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,smul_eq_mul,
    probability_left_rectangle hp ht, mul_one]
  have hη : η.real univ = p := by
    rw [measureReal_def,Measure.restrict_apply_univ,unitMeasure_Iic_value hp,ENNReal.toReal_ofReal hp.1]
  rw [hη]
  ring

end
end PersymmetricExtremals.Chains.StringMeasure
