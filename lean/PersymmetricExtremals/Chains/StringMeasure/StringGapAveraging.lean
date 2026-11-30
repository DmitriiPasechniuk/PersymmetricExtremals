import PersymmetricExtremals.Chains.StringMeasure.StringSlopeTransport

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal Interval Topology InnerProductSpace
noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

local notation "P" => (cdf (stringMeasure m hm hc) : ℝ → ℝ)
local notation "Y" => (stringQuantile m hm hc)
local notation "R" => (stringQuantileRight m hm hc)
local notation "θ" => (stringTheta m hm hc)

theorem stringQuantileRight_measurable :
    Measurable (fun p : UnitPoint => R p) := by
  apply Monotone.measurable
  intro p q hpq
  have hpc : (p:ℝ)≤q := hpq
  rcases hpc.eq_or_lt with he | hl
  · have he' : p=q := Subtype.ext he
    rw [he']
  have hR (p : UnitPoint) : P (R p)=p := by
    have hp : R p ∈ Icc (Y p) (R p) :=
      ⟨(stringQuantileRight_properties m hm hc p).1,le_rfl⟩
    rw [← (stringQuantileRight_properties m hm hc p).2.1] at hp
    exact hp
  by_contra! hqp
  have h := monotone_cdf (stringMeasure m hm hc) hqp.le
  change P (R q)≤P (R p) at h
  rw [hR q,hR p] at h
  exact hl.not_ge h

theorem stringFormDomain_continuous {g : ℝ → ℝ} (hg : StringFormDomain m hm hc g) :
    Continuous g := by
  apply continuous_iff_continuousAt.2
  intro x
  have hx : x∈Ioo (x-1) (x+1) := ⟨sub_lt_self _ (by norm_num),lt_add_of_pos_right _ (by norm_num)⟩
  have hab : x-1≤x+1 := hx.1.le.trans hx.2.le
  have h := (hg.locallyAC (x-1) (x+1)).continuousOn
  rw [uIcc_of_le hab] at h
  exact (h x (Ioo_subset_Icc_self hx)).continuousAt
    (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)

theorem stringQuantileSlope_measurable {g : ℝ → ℝ} (hg : StringFormDomain m hm hc g) :
    Measurable (stringQuantileSlope m hm hc g) := by
  have hY : Measurable (fun p : UnitPoint => Y p) := quantile_measurableOnUnit
  have hR := stringQuantileRight_measurable m hm hc
  have hgC := stringFormDomain_continuous m hm hc hg
  have hM : Measurable (fun p : UnitPoint => bridgeWeight p) := by unfold bridgeWeight; fun_prop
  exact ((((hgC.measurable.comp hR).sub (hgC.measurable.comp hY)).div (hR.sub hY)).ite
    (measurableSet_lt hY hR) ((measurable_deriv g).comp hY)).div hM

/-- The physical coordinate away from the gaps where the CDF is constant. -/
def stringGapAtoms : Set UnitPoint := {p | 0<θ {(p:ℝ)}}

theorem stringGapAtoms_countable : (stringGapAtoms m hm hc).Countable := by
  have : IsProbabilityMeasure θ := stringTheta_probability m hm hc
  unfold stringGapAtoms
  apply Measure.countable_meas_pos_of_disjoint_iUnion (μ := θ)
    (fun p : UnitPoint => measurableSet_singleton (p:ℝ))
  intro p q hpq
  exact disjoint_singleton_left.mpr (by
    simpa only [mem_singleton_iff] using fun h => hpq (Subtype.ext h))

theorem stringQuantile_at_nonatom {x : ℝ} (p : UnitPoint) (hp : P x=p)
    (h₀ : θ {(p:ℝ)}=0) : Y p=x := by
  obtain ⟨hle,hF,hAtom⟩ := stringQuantileRight_properties m hm hc p
  have hn : ¬Y p<R p := by
    intro hlt
    have h := hAtom.mpr hlt
    simp only [measureReal_def,h₀,ENNReal.toReal_zero,lt_self_iff_false] at h
  have he : R p=Y p := le_antisymm (le_of_not_gt hn) hle
  have hx : x∈P ⁻¹' {(p:ℝ)} := hp
  rw [hF,he] at hx
  exact le_antisymm hx.1 hx.2

theorem stringPhysicalSlope_quantile_average_on_fiber {g : ℝ → ℝ}
    (hg : StringFormDomain m hm hc g) (p : UnitPoint) (hp : 0 < (stringTheta m hm hc).real {(p:ℝ)}) :
    let V := stringPhysicalSlope m hm hc (stringQuantileSlope m hm hc g)
    let l := Y p
    let r := R p
    (∀ x∈Icc l r, V x = (g r-g l)/(r-l)) ∧
      (∫ x in Icc l r, V x) = ∫ x in Icc l r, deriv g x := by
  intro V l r
  have hgap := stringQuantileRight_properties m hm hc p
  have hlt : l<r := hgap.2.2.mp hp
  have hEq (x : ℝ) (hx : x∈Icc l r) : V x=(g r-g l)/(r-l) := by
    have hP : P x=p := by
      have hx' : x ∈ P ⁻¹' {(p:ℝ)} := by rw [hgap.2.1]; exact hx
      exact hx'
    change bridgeWeight (P x)*stringSlopeExtend (stringQuantileSlope m hm hc g) (P x)=_
    rw [hP,stringSlopeExtend_apply]
    unfold stringQuantileSlope
    dsimp only
    rw [ite_eq_left hlt,mul_div_cancel₀ _ (bridgeWeight_pos p.property).ne']
  refine ⟨hEq,?_⟩
  calc
    _ = ∫ _ : ℝ in Icc l r, (g r-g l)/(r-l) :=
      setIntegral_congr_fun measurableSet_Icc hEq
    _ = g r-g l := by
      rw [setIntegral_const,measureReal_def,Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le),smul_eq_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlt.le,
        (hg.locallyAC l r).integral_deriv_eq_sub]

private theorem stringPhysicalSlope_quantile_agree_off_atoms {g : ℝ → ℝ}
    {x : ℝ} (p : UnitPoint) (hp : P x = p) (h₀ : θ {(p:ℝ)}=0) :
    stringPhysicalSlope m hm hc (stringQuantileSlope m hm hc g) x=deriv g x := by
  unfold stringPhysicalSlope
  dsimp only
  rw [hp,stringSlopeExtend_apply,stringQuantileSlope_of_no_atom m hm hc g p h₀,
    stringQuantile_at_nonatom m hm hc p hp h₀,mul_div_cancel₀ _ (bridgeWeight_pos p.property).ne']

private theorem stringPhysicalSlope_gap_sq_le {g : ℝ → ℝ}
    (hg : StringFormDomain m hm hc g) (p : UnitPoint) (hp : 0 < (stringTheta m hm hc).real {(p:ℝ)}) :
    let V := stringPhysicalSlope m hm hc (stringQuantileSlope m hm hc g)
    (∫ x in Icc (Y p) (R p), (V x)^2) ≤ ∫ x in Icc (Y p) (R p), (deriv g x)^2 := by
  intro V
  let l := Y p
  let r := R p
  let c := (g r-g l)/(r-l)
  set μ := (volume : Measure ℝ).restrict (Icc l r) with hμdef
  have hlt : l<r := (stringQuantileRight_properties m hm hc p).2.2.mp hp
  have hμ : μ.real univ = r-l := by
    rw [measureReal_def,hμdef,Measure.restrict_apply_univ,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le)]
  have hD : MemLp (deriv g) 2 μ := hg.deriv_memLp.mono_measure Measure.restrict_le_self
  have hD₁ : Integrable (deriv g) μ := hD.integrable (by norm_num)
  have hD₂ : Integrable (fun x => (deriv g x)^2) μ := by
    refine (hD.integrable_mul hD).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply, pow_two]
  obtain ⟨hEq,hInt⟩ := stringPhysicalSlope_quantile_average_on_fiber m hm hc hg p hp
  have hDI : (∫ x, deriv g x ∂μ) = (r-l)*c := by
    rw [← hInt]
    calc
      _ = ∫ _ : ℝ, c ∂μ := setIntegral_congr_fun measurableSet_Icc hEq
      _ = _ := by rw [integral_const,hμ,smul_eq_mul]
  have hVI : (∫ x, (V x)^2 ∂μ) = (r-l)*c^2 := by
    calc
      _ = ∫ _ : ℝ, c^2 ∂μ := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        show (stringPhysicalSlope m hm hc (stringQuantileSlope m hm hc g) x)^2 = c^2
        rw [hEq x hx]
      _ = _ := by rw [integral_const,hμ,smul_eq_mul]
  have hnonneg : 0 ≤ ∫ x, (deriv g x-c)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hE (x : ℝ) : (deriv g x-c)^2=(deriv g x)^2-2*c*deriv g x+c^2 := by ring
  simp_rw [hE] at hnonneg
  rw [integral_add (f := fun x => (deriv g x)^2-2*c*deriv g x) (g := fun _ => c^2)
      (hD₂.sub (hD₁.const_mul (2*c))) (integrable_const _),
    integral_sub (f := fun x => (deriv g x)^2) (g := fun x => 2*c*deriv g x)
      hD₂ (hD₁.const_mul (2*c)),integral_const_mul,integral_const,hμ,
    smul_eq_mul,hDI] at hnonneg
  rw [hVI]
  linarith only [hnonneg]

theorem stringPhysicalSlope_quantile_contraction {g : ℝ → ℝ}
    (hg : StringFormDomain m hm hc g) :
    let V := stringPhysicalSlope m hm hc (stringQuantileSlope m hm hc g)
    MemLp V 2 volume ∧ (∫ x, (V x)^2) ≤ ∫ x, (deriv g x)^2 := by
  intro V
  let ν := (volume : Measure ℝ)
  let B := stringGapAtoms m hm hc
  let F (p : UnitPoint) : Set ℝ := P ⁻¹' {(p:ℝ)}
  let U := P ⁻¹' Ioo (0:ℝ) 1
  let G := ⋃ p ∈ B, F p
  let M := U \ G
  let D (x : ℝ) := ENNReal.ofReal ((deriv g x)^2)
  let A (x : ℝ) := ENNReal.ofReal ((V x)^2)
  have hP : Measurable P := cdf_continuous.measurable
  have hU : MeasurableSet U := hP measurableSet_Ioo
  have hB : B.Countable := stringGapAtoms_countable m hm hc
  have hF (p : UnitPoint) : MeasurableSet (F p) := hP (measurableSet_singleton _)
  have hG : MeasurableSet G := MeasurableSet.biUnion hB fun p _ => hF p
  have hM : MeasurableSet M := hU.diff hG
  have hGsub : G ⊆ U := by
    intro x hx
    obtain ⟨p,_,hp⟩ := mem_iUnion₂.1 (show x ∈ ⋃ q ∈ B, P ⁻¹' {(q:ℝ)} from hx)
    change P x=p at hp
    show P x∈Ioo (0:ℝ) 1
    rw [hp]
    exact p.property
  have hSplit : G∪M=U := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hGsub hx
      · exact hx.1
    · intro hx
      by_cases hz : x∈G
      · exact Or.inl hz
      · exact Or.inr ⟨hx,hz⟩
  have hDisj : Disjoint G M := Set.disjoint_left.2 fun _ hx hy => hy.2 hx
  have hPP : B.PairwiseDisjoint F := by
    intro p _ q _ hpq
    apply Set.disjoint_left.2
    intro x hp hq
    change P x=p at hp
    change P x=q at hq
    exact hpq (Subtype.ext (hp.symm.trans hq))
  have hEqM (x : ℝ) (hx : x∈M) : V x=deriv g x := by
    let p : UnitPoint := ⟨P x,hx.1⟩
    have hp : θ {(p:ℝ)}=0 := by
      apply le_antisymm (le_of_not_gt ?_) zero_le
      intro h
      exact hx.2 (show x ∈ ⋃ q ∈ B, P ⁻¹' {(q:ℝ)} from mem_biUnion h rfl)
    exact stringPhysicalSlope_quantile_agree_off_atoms m hm hc p rfl hp
  have hVMeas : Measurable V := by
    have hW : Measurable bridgeWeight := by unfold bridgeWeight; fun_prop
    exact (hW.mul (stringSlopeExtend_measurable (stringQuantileSlope_measurable m hm hc hg))).comp hP
  have hD₂ : Integrable (fun x => (deriv g x)^2) ν := by
    refine (hg.deriv_memLp.integrable_mul hg.deriv_memLp).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply, pow_two]
  have hAeq : U.indicator A=A := by
    funext x
    by_cases hx : x∈U
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx]
    have hp : P x=0 ∨ P x=1 := by
      have hlo := cdf_nonneg (stringMeasure m hm hc) x
      have hhi := cdf_le_one (stringMeasure m hm hc) x
      rcases hlo.eq_or_lt with he|he
      · exact Or.inl he.symm
      · right
        apply le_antisymm hhi
        exact le_of_not_gt fun h => hx ⟨he,h⟩
    rcases hp with hp|hp <;> norm_num [A,V,stringPhysicalSlope,hp,bridgeWeight]
  have hFiber (p : UnitPoint) (hp : p∈B) :
      (∫⁻ x in F p, A x ∂ν) ≤ ∫⁻ x in F p, D x ∂ν := by
    have hfinite : θ {(p:ℝ)}≠∞ := (lt_of_le_of_lt (measure_mono (subset_univ _)) (by
      have h := (stringTheta_probability m hm hc).measure_univ
      rw [h]
      exact ENNReal.one_lt_top)).ne
    have hp' : 0<(stringTheta m hm hc).real {(p:ℝ)} := ENNReal.toReal_pos hp.ne' hfinite
    have hFp := (stringQuantileRight_properties m hm hc p).2.1
    have hA₀ : IntegrableOn (fun x => (V x)^2) (F p) ν := by
      show IntegrableOn (fun x => (V x)^2) (P ⁻¹' {(p:ℝ)}) ν
      rw [hFp]
      obtain ⟨he,_⟩ := stringPhysicalSlope_quantile_average_on_fiber m hm hc hg p hp'
      exact (integrableOn_congr_fun (fun x hx => congrArg (fun r : ℝ => r^2) (he x hx))
        measurableSet_Icc).2 (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hLE := stringPhysicalSlope_gap_sq_le m hm hc hg p hp'
    change (∫ x in Icc (Y p) (R p), (V x)^2) ≤ _ at hLE
    rw [← hFp] at hLE
    have ha := ofReal_integral_eq_lintegral_ofReal hA₀ (ae_of_all _ fun x => sq_nonneg (V x))
    have hd := ofReal_integral_eq_lintegral_ofReal (hD₂.integrableOn (s := F p))
      (ae_of_all _ fun x => sq_nonneg (deriv g x))
    change ∫⁻ x in F p, ENNReal.ofReal ((V x)^2) ∂ν ≤
      ∫⁻ x in F p, ENNReal.ofReal ((deriv g x)^2) ∂ν
    rw [← ha,← hd]
    exact ENNReal.ofReal_le_ofReal hLE
  have hBound : (∫⁻ x, A x ∂ν) ≤ ∫⁻ x, D x ∂ν := by
    calc
      _ = ∫⁻ x in U, A x ∂ν := by rw [← lintegral_indicator hU,hAeq]
      _ = (∫⁻ x in G, A x ∂ν)+(∫⁻ x in M, A x ∂ν) := by
        rw [← hSplit,lintegral_union hM hDisj]
      _ ≤ (∫⁻ x in G, D x ∂ν)+(∫⁻ x in M, D x ∂ν) := by
        apply add_le_add
        · show (∫⁻ x in ⋃ q ∈ B, F q, A x ∂ν) ≤ ∫⁻ x in ⋃ q ∈ B, F q, D x ∂ν
          rw [lintegral_biUnion hB (fun p _ => hF p) hPP,
            lintegral_biUnion hB (fun p _ => hF p) hPP]
          exact ENNReal.tsum_le_tsum fun p => hFiber p p.property
        · apply le_of_eq
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem hM] with x hx
          show ENNReal.ofReal ((V x)^2) = ENNReal.ofReal ((deriv g x)^2)
          rw [hEqM x hx]
      _ = ∫⁻ x in U, D x ∂ν := by rw [← hSplit,lintegral_union hM hDisj]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have hV₂ : Integrable (fun x => (V x)^2) ν := by
    refine ⟨(hVMeas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg (V x))]
    exact hBound.trans_lt ((hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun x => sq_nonneg (deriv g x))).1 hD₂.hasFiniteIntegral)
  refine ⟨(stringSlope_integrable_sq_iff hVMeas).1 hV₂,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (V x)) hV₂.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (deriv g x)) hD₂.aestronglyMeasurable]
  apply ENNReal.toReal_mono _ hBound
  exact ((hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x => sq_nonneg (deriv g x))).1 hD₂.hasFiniteIntegral).ne

/-- The free-end condition removes the derivative almost everywhere on the
saturated parts of the physical CDF. -/
theorem stringFormDomain_deriv_zero_saturated_ae {g : ℝ → ℝ}
    (hg : StringFormDomain m hm hc g) :
    ∀ᵐ x ∂volume, (P x=0 ∨ P x=1) → deriv g x=0 := by
  let A := P ⁻¹' {(0:ℝ)}
  let B := P ⁻¹' {(1:ℝ)}
  obtain ⟨a,b,ha,hb⟩ := stringCDF_saturated m hm hc
  have hAne : A.Nonempty := ⟨a,ha⟩
  have hBne : B.Nonempty := ⟨b,hb⟩
  have hAb : BddAbove A := by
    refine ⟨b,?_⟩
    intro x hx
    by_contra! ht
    have h := monotone_cdf (stringMeasure m hm hc) ht.le
    change P b≤P x at h
    change P x=0 at hx
    rw [hb,hx] at h
    norm_num at h
  have hBb : BddBelow B := by
    refine ⟨a,?_⟩
    intro x hx
    by_contra! ht
    have h := monotone_cdf (stringMeasure m hm hc) ht.le
    change P x≤P a at h
    change P x=1 at hx
    rw [ha,hx] at h
    norm_num at h
  filter_upwards [Measure.ae_ne volume (sSup A),Measure.ae_ne volume (sInf B)] with x hA hB hx
  rcases hx with hx | hx
  · have h := lt_of_le_of_ne (le_csSup hAb (show x∈A from hx)) hA
    obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup hAne h
    have hPy : P y=0 := hy
    apply HasDerivAt.deriv
    apply (hasDerivAt_const x (g y)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hxy] with z hz
    have hzP : P z=0 := le_antisymm ((monotone_cdf _ hz.le).trans_eq hPy) (cdf_nonneg _ _)
    exact hg.freeEnds z y hz.le (Or.inl ⟨hzP,hPy⟩)
  · have h := lt_of_le_of_ne (csInf_le hBb (show x∈B from hx)) (Ne.symm hB)
    obtain ⟨y,hy,hyx⟩ := exists_lt_of_csInf_lt hBne h
    have hPy : P y=1 := hy
    apply HasDerivAt.deriv
    apply (hasDerivAt_const x (g y)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hyx] with z hz
    have hzP : P z=1 := le_antisymm (cdf_le_one _ _) (hPy.symm.trans_le (monotone_cdf _ hz.le))
    exact (hg.freeEnds y z hz.le (Or.inr ⟨hPy,hzP⟩)).symm

/-- Affine physical gaps are compatible with the lifted mean slope
for purposes of the derivative norm. -/
def StringAffineGaps (g : ℝ → ℝ) : Prop :=
  ∀ p : UnitPoint, Y p<R p → ∀ x∈Icc (Y p) (R p),
    g x=g (Y p)+(g (R p)-g (Y p))/(R p-Y p)*(x-Y p)

theorem stringPhysicalSlope_affine_gaps_eq_ae {g : ℝ → ℝ}
    (hg : StringFormDomain m hm hc g) (ha : StringAffineGaps m hm hc g) :
    stringPhysicalSlope m hm hc (stringQuantileSlope m hm hc g) =ᵐ[volume] deriv g := by
  let V := stringPhysicalSlope m hm hc (stringQuantileSlope m hm hc g)
  let B := stringGapAtoms m hm hc
  let Z := (Y ∘ (Subtype.val : UnitPoint → ℝ)) '' B ∪
    (R ∘ (Subtype.val : UnitPoint → ℝ)) '' B
  have hZ : Z.Countable := ((stringGapAtoms_countable m hm hc).image _).union
    ((stringGapAtoms_countable m hm hc).image _)
  filter_upwards [hZ.ae_notMem volume,stringFormDomain_deriv_zero_saturated_ae m hm hc hg]
    with x hx hSat
  change V x=deriv g x
  by_cases hU : P x∈Ioo (0:ℝ) 1
  · let p : UnitPoint := ⟨P x,hU⟩
    by_cases hp : θ {(p:ℝ)}=0
    · exact stringPhysicalSlope_quantile_agree_off_atoms m hm hc p rfl hp
    have hPB : p∈B := pos_iff_ne_zero.2 hp
    have : IsProbabilityMeasure θ := stringTheta_probability m hm hc
    have hp' : 0<(stringTheta m hm hc).real {(p:ℝ)} := ENNReal.toReal_pos hp (measure_ne_top _ _)
    have hlt := (stringQuantileRight_properties m hm hc p).2.2.mp hp'
    have hxgap : x∈Icc (Y p) (R p) := by
      rw [← (stringQuantileRight_properties m hm hc p).2.1]
      rfl
    have hN₁ : x≠Y p := fun he => hx (Or.inl ⟨p,hPB,he.symm⟩)
    have hN₂ : x≠R p := fun he => hx (Or.inr ⟨p,hPB,he.symm⟩)
    have hI : x∈Ioo (Y p) (R p) :=
      ⟨lt_of_le_of_ne hxgap.1 hN₁.symm,lt_of_le_of_ne hxgap.2 hN₂⟩
    let c := (g (R p)-g (Y p))/(R p-Y p)
    have hC : HasDerivAt (fun y => g (Y p)+c*(y-Y p)) c x := by
      simpa using (((hasDerivAt_id x).sub_const (Y p)).const_mul c).const_add (g (Y p))
    have hDer := hC.congr_of_eventuallyEq (show g =ᶠ[𝓝 x] (fun y => g (Y p)+c*(y-Y p)) by
      filter_upwards [Ioo_mem_nhds hI.1 hI.2] with y hy
      exact ha p hlt y (Ioo_subset_Icc_self hy))
    rw [hDer.deriv]
    exact (stringPhysicalSlope_quantile_average_on_fiber m hm hc hg p hp').1 x hxgap
  have hp : P x=0 ∨ P x=1 := by
    have h₀ := cdf_nonneg (stringMeasure m hm hc) x
    have h₁ := cdf_le_one (stringMeasure m hm hc) x
    rcases h₀.eq_or_lt with h|h
    · exact Or.inl h.symm
    · exact Or.inr (le_antisymm h₁ (le_of_not_gt fun h' => hU ⟨h,h'⟩))
  rw [hSat hp]
  rcases hp with hp|hp <;> norm_num [V,stringPhysicalSlope,hp,bridgeWeight]

theorem stringQuantileSlope_memLp {g : ℝ → ℝ} (hg : StringFormDomain m hm hc g) :
    MemLp (stringQuantileSlope m hm hc g) 2 (stringThetaUnit m hm hc) :=
  (stringPhysicalSlope_memLp_iff m hm hc (stringQuantileSlope_measurable m hm hc hg)).1
    (stringPhysicalSlope_quantile_contraction m hm hc hg).1

/-- The gap-averaged probability derivative viewed in its L² space. -/
def stringQuantileSlopeLp {g : ℝ → ℝ} (hg : StringFormDomain m hm hc g) :
    BridgeL2 (stringThetaUnit m hm hc) :=
  (stringQuantileSlope_memLp m hm hc hg).toLp _

theorem stringQuantileSlopeLp_coeFn {g : ℝ → ℝ} (hg : StringFormDomain m hm hc g) :
    stringQuantileSlopeLp m hm hc hg =ᵐ[stringThetaUnit m hm hc] stringQuantileSlope m hm hc g :=
  (stringQuantileSlope_memLp m hm hc hg).coeFn_toLp

theorem stringQuantileSlope_energy {g : ℝ → ℝ} (hg : StringFormDomain m hm hc g) :
    let b := halfMeanDistance m hm hc
    let φ := stringQuantileSlopeLp m hm hc hg
    b*‖φ‖^2 ≤ (∫ x, (deriv g x)^2) ∧
      (StringAffineGaps m hm hc g → b*‖φ‖^2 = ∫ x, (deriv g x)^2) := by
  intro b φ
  have h := stringPhysicalSlope_quantile_contraction m hm hc hg
  have hs := stringPhysicalSlope_integral_sq m hm hc (stringQuantileSlope_measurable m hm hc hg)
  have hN : ‖φ‖^2 =
      ∫ p, (stringQuantileSlope m hm hc g p)^2 ∂stringThetaUnit m hm hc := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [stringQuantileSlopeLp_coeFn m hm hc hg] with p hp
    rw [hp,Real.inner_apply,pow_two]
  rw [hN,← hs]
  exact ⟨h.2,fun ha => integral_congr_ae
    ((stringPhysicalSlope_affine_gaps_eq_ae m hm hc hg ha).mono fun x hx => congr_arg (·^2) hx)⟩

theorem stringQuantileSlope_integral_cut {g : ℝ → ℝ} (hg : StringFormDomain m hm hc g)
    (p : UnitPoint) :
    let Φ := stringQuantileSlope m hm hc g
    (∫ x, deriv g x*bridgeLinearCut p (P x)) =
      ∫ x, stringPhysicalSlope m hm hc Φ x*bridgeLinearCut p (P x) := by
  intro Φ
  let B := stringGapAtoms m hm hc
  let S (q : B) := P ⁻¹' {(q.1:ℝ)}
  let G := ⋃ q : B, S q
  let M := Gᶜ
  let V := stringPhysicalSlope m hm hc Φ
  let T (x : ℝ) := bridgeLinearCut p (P x)
  let f (x : ℝ) := deriv g x*T x
  let k (x : ℝ) := V x*T x
  have hB := stringGapAtoms_countable m hm hc
  have : Countable B := hB.to_subtype
  have hP : Measurable P := cdf_continuous.measurable
  have hS (q : B) : MeasurableSet (S q) := hP (measurableSet_singleton _)
  have hG : MeasurableSet G := MeasurableSet.iUnion hS
  have hM : MeasurableSet M := hG.compl
  have hDisj : Disjoint G M := disjoint_compl_right
  have hPP : Pairwise (Function.onFun Disjoint S) := by
    intro q r hqr
    apply Set.disjoint_left.2
    intro x hx hy
    change P x=(q.1:ℝ) at hx
    change P x=(r.1:ℝ) at hy
    exact hqr (Subtype.ext (Subtype.ext (hx.symm.trans hy)))
  have hTMeas : Measurable T :=
    (measurable_id.sub (measurable_const.ite measurableSet_Ioi measurable_const)).comp hP
  have hTEnd (x : ℝ) (h : P x=0 ∨ P x=1) : T x=0 := by
    rcases h with h|h
    · simp [T,bridgeLinearCut,h,not_lt_of_ge p.property.1.le]
    · simp [T,bridgeLinearCut,h,p.property.2]
  have hTI : MemLp T 2 volume := by
    obtain ⟨a,b,ha,hb⟩ := stringCDF_saturated m hm hc
    let E := Icc a b
    have hE : E.indicator T=T := by
      funext x
      by_cases hx : x∈E
      · exact indicator_of_mem hx _
      rw [indicator_of_notMem hx]
      symm
      apply hTEnd
      by_cases h : x<a
      · left
        exact le_antisymm ((monotone_cdf (stringMeasure m hm hc) h.le).trans_eq ha) (cdf_nonneg _ _)
      · right
        have hx' : b<x := lt_of_not_ge fun hh => hx ⟨le_of_not_gt h,hh⟩
        exact le_antisymm (cdf_le_one _ _) (hb.symm.trans_le (monotone_cdf _ hx'.le))
    rw [← hE,memLp_indicator_iff_restrict measurableSet_Icc]
    refine MemLp.of_bound hTMeas.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact bridgeLinearCut_abs_le_one p ⟨cdf_nonneg _ _,cdf_le_one _ _⟩
  have hf : Integrable f := hg.deriv_memLp.integrable_mul hTI
  have hk : Integrable k := (stringPhysicalSlope_quantile_contraction m hm hc hg).1.integrable_mul hTI
  have hfFiber (q : B) : (∫ x in S q, f x) = ∫ x in S q, k x := by
    have : IsProbabilityMeasure θ := stringTheta_probability m hm hc
    have hq : 0 < (stringTheta m hm hc).real {(q.1:ℝ)} := ENNReal.toReal_pos q.property.ne' (measure_ne_top _ _)
    have hG := stringPhysicalSlope_quantile_average_on_fiber m hm hc hg q.1 hq
    have hS' : S q = Icc (Y q.1) (R q.1) := (stringQuantileRight_properties m hm hc q.1).2.1
    have hF (x : ℝ) (hx : x∈S q) : T x = bridgeLinearCut p q.1 := by
      change P x=(q.1:ℝ) at hx
      change bridgeLinearCut p (P x)=_
      rw [hx]
    calc
      _ = ∫ x in S q, deriv g x*bridgeLinearCut p q.1 :=
        setIntegral_congr_fun (hS q) (by intro x hx; unfold f; rw [hF x hx])
      _ = ∫ x in S q, V x*bridgeLinearCut p q.1 := by
        rw [integral_mul_const,integral_mul_const,hS',hG.2]
      _ = _ := (setIntegral_congr_fun (hS q) (by intro x hx; unfold k; rw [hF x hx])).symm
  have hM' (x : ℝ) (hx : x∈M) : f x=k x := by
    by_cases hU : P x ∈ Ioo (0:ℝ) 1
    · let q : UnitPoint := ⟨P x,hU⟩
      have hAtom : θ {(q:ℝ)}=0 := by
        apply le_antisymm (le_of_not_gt ?_) zero_le
        intro h
        exact hx (mem_iUnion.2 ⟨⟨q,h⟩,rfl⟩)
      show deriv g x*T x=stringPhysicalSlope m hm hc (stringQuantileSlope m hm hc g) x*T x
      rw [stringPhysicalSlope_quantile_agree_off_atoms m hm hc q rfl hAtom]
    · have hE : P x=0 ∨ P x=1 := by
        have h₀ := cdf_nonneg (stringMeasure m hm hc) x
        have h₁ := cdf_le_one (stringMeasure m hm hc) x
        rcases h₀.eq_or_lt with h|h
        · exact Or.inl h.symm
        · exact Or.inr (le_antisymm h₁ (le_of_not_gt fun h' => hU ⟨h,h'⟩))
      simp [f,k,hTEnd x hE]
  change (∫ x, f x) = ∫ x, k x
  have hG' : (∫ x in G, f x) = ∫ x in G, k x := by
    show (∫ x in ⋃ q : B, S q, f x) = ∫ x in ⋃ q : B, S q, k x
    rw [integral_iUnion hS hPP hf.integrableOn,integral_iUnion hS hPP hk.integrableOn]
    simp_rw [hfFiber]
  have hU : G ∪ M = univ := union_compl_self G
  calc (∫ x, f x) = ∫ x in G ∪ M, f x := by rw [hU, Measure.restrict_univ]
    _ = (∫ x in G, f x) + ∫ x in M, f x :=
      setIntegral_union hDisj hM hf.integrableOn hf.integrableOn
    _ = (∫ x in G, k x) + ∫ x in M, k x := by rw [hG', setIntegral_congr_fun hM hM']
    _ = ∫ x in G ∪ M, k x := (setIntegral_union hDisj hM hk.integrableOn hk.integrableOn).symm
    _ = ∫ x, k x := by rw [hU, Measure.restrict_univ]

end
end PersymmetricExtremals.Chains.StringMeasure
