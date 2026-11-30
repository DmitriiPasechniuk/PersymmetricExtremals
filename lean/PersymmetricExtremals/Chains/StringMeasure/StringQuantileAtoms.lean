import PersymmetricExtremals.Chains.StringMeasure.StringGapAveraging
import PersymmetricExtremals.Chains.Packing.ArticleSpectrum

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

local notation "P" => (cdf (stringMeasure m hm hc) : ℝ → ℝ)
local notation "Y" => (stringQuantile m hm hc)
local notation "R" => (stringQuantileRight m hm hc)
local notation "θ" => (stringTheta m hm hc)
local notation "μₛ" => (stringMeasure m hm hc)
local notation "ρₛ" => (stringDensity m hm hc)

theorem stringMeasure_Ioc (a b : ℝ) : μₛ (Ioc a b) = ENNReal.ofReal (P b - P a) := by
  have h := StieltjesFunction.measure_Ioc (cdf (stringMeasure m hm hc)) a b
  rw [measure_cdf] at h
  exact h

/-- A set of zero string mass carries zero density almost everywhere. -/
theorem stringDensity_ae_zero_of_null {E : Set ℝ} (hE : MeasurableSet E) (h0 : μₛ E = 0) :
    ∀ᵐ y ∂volume.restrict E, ρₛ y = 0 := by
  have h : μₛ E = ∫⁻ y in E, ENNReal.ofReal (ρₛ y) := by
    unfold stringMeasure
    rw [withDensity_apply _ hE]
  rw [h0, eq_comm, lintegral_eq_zero_iff (stringDensity_measurable m hm hc).ennreal_ofReal] at h
  filter_upwards [h] with y hy
  have hy' : ENNReal.ofReal (ρₛ y) = 0 := hy
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hy') (stringDensity_nonneg m hm hc y)

/-- A set on which the density vanishes everywhere has zero string mass. -/
theorem stringMeasure_null_of_density_zero {E : Set ℝ} (hE : MeasurableSet E)
    (h : ∀ y ∈ E, ρₛ y = 0) : μₛ E = 0 := by
  unfold stringMeasure
  rw [withDensity_apply _ hE]
  rw [setLIntegral_congr_fun hE (g := fun _ => 0) (fun y hy => by simp [h y hy]), lintegral_zero]

/-- An open interval of positive length where the density is positive has positive mass. -/
theorem stringMeasure_pos_of_density_pos {c d : ℝ} (hcd : c < d) (hpos : ∀ y ∈ Ioo c d, 0 < ρₛ y) :
    0 < μₛ (Ioo c d) := by
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  have h := stringDensity_ae_zero_of_null m hm hc measurableSet_Ioo h0
  have hF : ∀ᵐ y ∂volume.restrict (Ioo c d), False := by
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with y hy hy'
    exact (hpos y hy').ne' hy
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero, Real.volume_Ioo] at hF
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne' hF

/-- At an atom the level interval of the distribution is a gap of the support:
it carries no mass, and every interval reaching past either end carries mass. -/
theorem stringQuantile_atom_gap (p : UnitPoint) (hp : 0 < θ {(p:ℝ)}) :
    Y p < R p ∧ μₛ (Ioo (Y p) (R p)) = 0 ∧
      (∀ y < Y p, 0 < μₛ (Ioc y (Y p))) ∧ (∀ y > R p, 0 < μₛ (Ioc (R p) y)) := by
  have : IsProbabilityMeasure θ := stringTheta_probability m hm hc
  obtain ⟨hle, hF, hAtom⟩ := stringQuantileRight_properties m hm hc p
  have hlt : Y p < R p := hAtom.mp (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))
  have hPl : P (Y p) = p := by
    have h : Y p ∈ P ⁻¹' {(p:ℝ)} := by rw [hF]; exact ⟨le_rfl, hle⟩
    exact h
  have hPr : P (R p) = p := by
    have h : R p ∈ P ⁻¹' {(p:ℝ)} := by rw [hF]; exact ⟨hle, le_rfl⟩
    exact h
  refine ⟨hlt, ?_, ?_, ?_⟩
  · refine measure_mono_null Ioo_subset_Ioc_self ?_
    rw [stringMeasure_Ioc, hPl, hPr, sub_self, ENNReal.ofReal_zero]
  · intro y hy
    have hPy : P y < p := by
      by_contra h
      have := (quantile_le_iff (μ := stringMeasure m hm hc) p.property).mpr (le_of_not_gt h)
      exact absurd hy (not_lt.mpr this)
    rw [stringMeasure_Ioc, hPl]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hPy)
  · intro y hy
    have hPy : p < P y := by
      by_contra h
      have h1 : P y = p :=
        le_antisymm (le_of_not_gt h) (hPr ▸ monotone_cdf μₛ hy.le)
      have h2 : y ∈ P ⁻¹' {(p:ℝ)} := h1
      rw [hF] at h2
      exact absurd hy (not_lt.mpr h2.2)
    rw [stringMeasure_Ioc, hPr]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hPy)

/-- Atoms of θ lie in the open unit interval. -/
theorem stringTheta_atom_mem {p : ℝ} (hp : 0 < θ {p}) : p ∈ Ioo (0:ℝ) 1 := by
  by_contra hmem
  have hac : θ ≪ quantileMeasure μₛ := by
    rw [stringTheta_literal_formula m hm hc]
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  have h0 : quantileMeasure μₛ {p} = 0 := by
    unfold quantileMeasure
    rw [Measure.restrict_apply (measurableSet_singleton p)]
    rw [show ({p} : Set ℝ) ∩ Ioo 0 1 = ∅ from
      Set.eq_empty_of_forall_notMem fun x hx => hmem (hx.1 ▸ hx.2), measure_empty]
  exact hp.ne' (hac h0)

variable {m hm hc}

/-- Atoms and absolute continuity when the density is positive exactly on a
finite union of nondegenerate closed intervals. -/
theorem stringTheta_atoms_of_intervals {k : ℕ} (a b : Fin k → ℝ)
    (hρ : ∀ y, 0 < ρₛ y ↔ ∃ i, y ∈ Icc (a i) (b i)) :
    {p : ℝ | 0 < θ {p}}.Finite ∧
      ((stringTheta m hm hc).restrict {p : ℝ | 0 < θ {p}}ᶜ) ≪ volume := by
  have : IsProbabilityMeasure θ := stringTheta_probability m hm hc
  let K := ⋃ i, Icc (a i) (b i)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i => isClosed_Icc
  have hKρ : ∀ y, 0 < ρₛ y ↔ y ∈ K := fun y => (hρ y).trans mem_iUnion.symm
  -- every atom is the image of a right end of an interval
  have hAtoms : {p : ℝ | 0 < θ {p}} ⊆ range (fun i => P (b i)) := by
    intro p hp
    have hp : 0 < θ {p} := hp
    let q : UnitPoint := ⟨p, stringTheta_atom_mem m hm hc hp⟩
    obtain ⟨hlt, hgap, hleft, _⟩ := stringQuantile_atom_gap m hm hc q hp
    have hlK : Y q ∈ K := by
      rw [← hK.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have hpos := hleft (Y q - ε) (sub_lt_self _ hε)
      by_contra hno
      simp only [not_exists, not_and, not_lt] at hno
      have hz : ∀ z ∈ Ioc (Y q - ε) (Y q), ρₛ z = 0 := by
        intro z hz
        have hzK : z ∉ K := fun hzK => by
          have := hno z hzK
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.2)] at this
          linarith only [this, hz.1]
        exact le_antisymm (not_lt.mp fun h => hzK ((hKρ z).mp h)) (stringDensity_nonneg m hm hc z)
      exact hpos.ne' (stringMeasure_null_of_density_zero m hm hc measurableSet_Ioc hz)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hlK
    refine ⟨i, ?_⟩
    have hbi : b i = Y q := by
      by_contra hne
      have hgt : Y q < b i := lt_of_le_of_ne hi.2 (Ne.symm hne)
      have hpos := stringMeasure_pos_of_density_pos m hm hc (lt_min hgt hlt)
        (fun y hy => (hρ y).mpr ⟨i, hi.1.trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩)
      exact hpos.ne' (measure_mono_null (Ioo_subset_Ioo_right (min_le_right _ _)) hgap)
    change P (b i) = p
    rw [hbi]
    exact cdf_quantile q.property
  have hFin : {p : ℝ | 0 < θ {p}}.Finite := (finite_range _).subset hAtoms
  refine ⟨hFin, ?_⟩
  have hA : MeasurableSet {p : ℝ | 0 < θ {p}} := hFin.measurableSet
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
  rw [Measure.restrict_apply hs]
  have hac : θ ≪ quantileMeasure μₛ := by
    rw [stringTheta_literal_formula m hm hc]
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  apply hac
  have hP : Measurable P := cdf_continuous.measurable
  unfold quantileMeasure
  rw [Measure.restrict_apply (hs.inter hA.compl), Measure.map_apply hP
    ((hs.inter hA.compl).inter measurableSet_Ioo)]
  -- split into the positive and zero density parts
  let T := P ⁻¹' (s ∩ {p : ℝ | 0 < θ {p}}ᶜ ∩ Ioo 0 1)
  have hsub : T ⊆ P ⁻¹' s ∩ {y | 0 < ρₛ y} := by
    intro y hy
    refine ⟨hy.1.1, ?_⟩
    by_contra hz
    have hρ0 : ρₛ y = 0 := le_antisymm (not_lt.mp hz) (stringDensity_nonneg m hm hc y)
    have hyK : y ∉ K := fun h => ((hKρ y).mpr h).ne' hρ0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl y hyK
    have hzero : ∀ z ∈ Ioc y (y + ε/2), ρₛ z = 0 := by
      intro z hz
      have hzK : z ∉ K := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
        linarith only [hz.2, hε])
      exact le_antisymm (not_lt.mp fun h => hzK ((hKρ z).mp h)) (stringDensity_nonneg m hm hc z)
    have hnull := stringMeasure_null_of_density_zero m hm hc measurableSet_Ioc hzero
    rw [stringMeasure_Ioc, ENNReal.ofReal_eq_zero] at hnull
    have hmono := monotone_cdf μₛ (show y ≤ y + ε/2 by linarith only [hε])
    have hEq : P (y + ε/2) = P y := le_antisymm (by linarith only [hnull]) hmono
    let q : UnitPoint := ⟨P y, hy.2⟩
    obtain ⟨_, hF, hAtom⟩ := stringQuantileRight_properties m hm hc q
    have h1 : y ∈ P ⁻¹' {(q:ℝ)} := rfl
    have h2 : y + ε/2 ∈ P ⁻¹' {(q:ℝ)} := hEq
    rw [hF] at h1 h2
    have hlt : Y q < R q := by linarith only [h1.1, h2.2, hε]
    have hθ := hAtom.mpr hlt
    exact hy.1.2 (show 0 < θ {P y} from ENNReal.toReal_pos_iff.mp hθ |>.1)
  refine measure_mono_null hsub ?_
  have hsP : μₛ (P ⁻¹' s) = 0 := by
    rw [← Measure.map_apply hP hs, (stringQuantile_cdf_pushforwards m hm hc).2]
    show (volume.restrict (Ioo (0:ℝ) 1)) s = 0
    exact le_antisymm ((Measure.le_iff'.1 Measure.restrict_le_self s).trans hs0.le) zero_le
  have hae := stringDensity_ae_zero_of_null m hm hc (hP hs) hsP
  have hmeas : MeasurableSet {y | 0 < ρₛ y} := (stringDensity_measurable m hm hc) measurableSet_Ioi
  have h1 : volume.restrict (P ⁻¹' s) {y | 0 < ρₛ y} = 0 :=
    measure_mono_null (fun y (hy : 0 < ρₛ y) => hy.ne') (ae_iff.mp hae)
  rw [Measure.restrict_apply hmeas, inter_comm] at h1
  exact h1

end
end PersymmetricExtremals.Chains.StringMeasure
