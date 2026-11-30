import PersymmetricExtremals.Chains.StringMeasure.KernelStrictForm
import PersymmetricExtremals.Chains.StringMeasure.QuantileDerivative
import PersymmetricExtremals.Chains.Continuum.OrderedSpectrum

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem independent_mass_slices (m : PackingDensity) (hm : 0 < ∫ x, m.value x)
    (n : ℕ) : ∃ v : Fin (n+1) → m.space, LinearIndependent ℝ v := by
  have hM : m.measure univ = ENNReal.ofReal (∫ x, m.value x) := by
    rw [PackingDensity.measure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal m.integrable (Eventually.of_forall m.nonneg)]
  let ν := (m.measure univ)⁻¹ • m.measure
  have hne : m.measure univ ≠ 0 := by rw [hM]; exact (ENNReal.ofReal_pos.mpr hm).ne'
  let : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]
  let : NullSingletonClass m.measure := by
    unfold PackingDensity.measure
    infer_instance
  let : NullSingletonClass ν := by
    constructor
    intro x
    unfold ν
    rw [Measure.smul_apply,measure_singleton,smul_eq_mul,mul_zero]
  let F := (cdf ν : ℝ → ℝ)
  have hF : Continuous F := cdf_continuous
  let N : ℝ := (n:ℝ)+1
  have hN : 0 < N := by dsimp [N]; positivity
  let J (i : Fin (n+1)) := Ioo ((i:ℝ)/N) (((i:ℝ)+1)/N)
  let S (i : Fin (n+1)) := F ⁻¹' J i
  have hmS (i : Fin (n+1)) : MeasurableSet (S i) :=
    hF.measurable measurableSet_Ioo
  have hμ (i : Fin (n+1)) : 0 < m.measure (S i) := by
    have hN' : (i:ℝ)+1 ≤ N := by
      dsimp [N]
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hsub : J i ⊆ Ioo (0:ℝ) 1 := by
      intro t ht
      refine ⟨(div_nonneg (by positivity) hN.le).trans_lt ht.1,ht.2.trans_le ?_⟩
      exact (div_le_iff₀ hN).2 (by simpa only [one_mul] using hN')
    have hpos : 0 < ν (S i) := by
      change 0 < ν (F ⁻¹' J i)
      rw [← Measure.map_apply hF.measurable measurableSet_Ioo]
      change 0 < ν.map (cdf ν : ℝ → ℝ) (J i)
      rw [cdf_map_unitMeasure,unitMeasure,Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr hsub,Real.volume_Ioo,ENNReal.ofReal_pos]
      exact sub_pos.mpr (div_lt_div_of_pos_right (lt_add_one _) hN)
    change 0 < ((m.measure univ)⁻¹ • m.measure) (S i) at hpos
    rw [Measure.smul_apply,smul_eq_mul] at hpos
    exact (ENNReal.mul_pos_iff.mp hpos).2
  have habove {i j : Fin (n+1)} (hij : i < j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.2
    intro x hxi hxj
    have hh : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hi : F x < ((i:ℝ)+1)/N := hxi.2
    have hj : (j:ℝ)/N < F x := hxj.1
    exact (lt_asymm hj (hi.trans_le (div_le_div_of_nonneg_right hh hN.le)))
  let v (i : Fin (n+1)) : m.space := indicatorConstLp 2 (hmS i) (measure_ne_top _ _) (1:ℝ)
  have hpair (i j : Fin (n+1)) :
      ⟪v i,v j⟫_ℝ = m.measure.real (S i ∩ S j) :=
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hmS i) (hmS j)
  refine ⟨v,linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_⟩
  · intro i hi
    have H := hpair i i
    rw [hi, inner_zero_left, inter_self] at H
    exact (ENNReal.toReal_pos (hμ i).ne' (measure_ne_top _ _)).ne' H.symm
  · intro i j hij
    have hdisj : Disjoint (S i) (S j) :=
      (lt_or_gt_of_ne hij).elim habove (fun h => (habove h).symm)
    rw [hpair, hdisj.inter_eq, measureReal_empty]

/-- The weighted continuum kernel has a positive eigenvalue at every
finite rank. Atomlessness gives arbitrarily many independent functions. -/
theorem packingKernel_eigenvalue_pos (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (n : ℕ) :
    0 < m.eigenvalue n := by
  have hc : IsCompactOperator m.kernel := by
    have h := isCompact_of_adjoint_comp m.evaluation
      (m.evaluation_gram ▸ densityOperator_isCompact m.integrable)
    exact h.comp_clm _
  have hGram : orderedSpectrum m.featureGram = orderedSpectrum m.kernel :=
    m.evaluation_gram ▸ orderedSpectrum_gram m.evaluation
  have hspec : orderedSpectrum m.kernel = m.eigenvalue := by
    rw [← hGram, orderedSpectrum_eq_of_data m.featureSpectralData]
    rfl
  obtain ⟨c,hc'⟩ := orderedSpectrum_constraints m.kernel hc (kernel_positive m).isSymmetric n
  obtain ⟨v,hv⟩ := independent_mass_slices m hm n
  let S := Submodule.span ℝ (range v)
  let P : S →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi (fun i => (innerSL ℝ (c i)).toLinearMap.comp S.subtype)
  have hd : Module.finrank ℝ S = n+1 := by simpa using finrank_span_eq_card hv
  have hP : P.ker ≠ ⊥ := by
    intro hz
    have hh := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hz)
    rw [hd,Module.finrank_pi] at hh
    simp at hh
  obtain ⟨x,hx,hne⟩ := P.ker.ne_bot_iff.mp hP
  have hxne : (x:m.space) ≠ 0 := fun h => hne (Subtype.ext h)
  have hhigh := hc' (x:m.space) (fun i => congrFun (LinearMap.mem_ker.mp hx) i)
  rw [hspec] at hhigh
  by_contra! hneg
  exact (kernel_inner_pos m hxne).not_ge
    (hhigh.trans (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)))

end
end PersymmetricExtremals.Chains.StringMeasure
