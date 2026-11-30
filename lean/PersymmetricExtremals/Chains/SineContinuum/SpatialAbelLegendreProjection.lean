import PersymmetricExtremals.Chains.SineContinuum.LegendreHilbertBasis
import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelDensityContinuity
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalLegendreBound
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace PersymmetricExtremals.Chains.SineContinuum

open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

attribute [local instance] Measure.Subtype.measureSpace

set_option backward.isDefEq.respectTransparency false

def spatialAbelLegendreCoefficient (j : ℕ) : ℝ :=
  2 * profileXi j / (π * profileFrequency j)

theorem spatialAbelLegendreCoefficient_summable
    (hXi : Summable (fun j => |profileXi j| / profileFrequency j)) :
    Summable (fun j => |spatialAbelLegendreCoefficient j|) := by
  convert hXi.mul_left (2/π) using 1
  funext j
  unfold spatialAbelLegendreCoefficient
  have hv : 0 < profileFrequency j := by unfold profileFrequency; positivity
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_mul,abs_of_pos pi_pos,abs_of_pos hv]
  ring

private theorem profileXi_eq_legendreValue (j : ℕ) :
    profileXi j = π * profileFrequency j ^ 2 *
      ∫ p in (0:ℝ)..1, profileAbelDensity p * legendreValue j p := by
  unfold profileXi
  congr 1
  apply intervalIntegral.integral_congr
  intro p _
  have hL : legendre j (1-2*p) = legendreValue j p := by
    unfold legendre legendreValue
    rw [show (1-(1-2*p))/2=p by ring]
  exact congrArg (fun x => profileAbelDensity p*x) hL

private theorem legendreInterval_isOpenPosMeasure : (volume : Measure LegendreInterval).IsOpenPosMeasure := by
  constructor
  intro U hU hNonempty
  rcases isOpen_induced_iff.mp hU with ⟨V,hV,rfl⟩
  obtain ⟨x,hx⟩ := hNonempty
  have hxClosure : (x:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact x.property
  have hInter : (V ∩ Ioo (0:ℝ) 1).Nonempty :=
    mem_closure_iff_nhds.1 hxClosure V (hV.mem_nhds hx)
  rw [volume_preimage_coe measurableSet_Icc.nullMeasurableSet hV.measurableSet]
  exact ((hV.inter isOpen_Ioo).measure_pos volume hInter).trans_le
    (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self)) |>.ne'

private def spatialAbelDensityMap : C(LegendreInterval, ℝ) :=
  ⟨fun p => profileAbelDensity p, continuousOn_iff_continuous_domRestrict.mp spatialAbelDensity_continuousOn⟩

private def spatialAbelLegendreMap (j : ℕ) : C(LegendreInterval, ℝ) :=
  spatialAbelLegendreCoefficient j • (shifted j).toContinuousMapOn LegendreInterval

private theorem spatialAbelLegendreMap_norm (j : ℕ) :
    ‖spatialAbelLegendreMap j‖ ≤ |spatialAbelLegendreCoefficient j| := by
  apply (ContinuousMap.norm_le (spatialAbelLegendreMap j) (abs_nonneg _)).2
  intro p
  change ‖spatialAbelLegendreCoefficient j * legendreValue j p‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs (spatialAbelLegendreCoefficient j)]
  exact mul_le_of_le_one_right (abs_nonneg _) (spatialNormal_legendre_norm_le_one j p.property)

private theorem spatialAbelDensity_basis_inner (j : ℕ) :
    inner ℝ (legendreHilbertBasis j) (ContinuousMap.toLp 2 volume ℝ spatialAbelDensityMap) =
      sqrt (2*(j:ℝ)+1) *
        ∫ p in (0:ℝ)..1, profileAbelDensity p * legendreValue j p := by
  rw [legendreHilbertBasis_apply,normalizedLegendre,inner_smul_left]
  congr 1
  rw [L2.inner_def]
  have hAE : (fun p : LegendreInterval =>
      inner ℝ (polynomialL2 (shifted j) p) (ContinuousMap.toLp 2 volume ℝ spatialAbelDensityMap p))
      =ᵐ[volume] (fun p : LegendreInterval => profileAbelDensity p * legendreValue j p) := by
    filter_upwards [polynomialL2_ae (shifted j),
      ContinuousMap.coeFn_toLp volume spatialAbelDensityMap (p:=2) (𝕜:=ℝ)] with p hP hF
    rw [hP,hF]
    rfl
  rw [integral_congr_ae hAE,
    integral_subtype measurableSet_Icc (fun p : ℝ => profileAbelDensity p * legendreValue j p),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

private theorem spatialAbelLegendreMap_toLp (j : ℕ) :
    ContinuousMap.toLp 2 (volume : Measure LegendreInterval) ℝ (spatialAbelLegendreMap j) =
      legendreHilbertBasis.repr (ContinuousMap.toLp 2 volume ℝ spatialAbelDensityMap) j •
        legendreHilbertBasis j := by
  rw [legendreHilbertBasis.repr_apply_apply,spatialAbelDensity_basis_inner,
    legendreHilbertBasis_apply,normalizedLegendre,smul_smul]
  unfold spatialAbelLegendreMap
  rw [map_smul]
  change spatialAbelLegendreCoefficient j • polynomialL2 (shifted j) = _
  congr 1
  let J := ∫ p in (0:ℝ)..1, profileAbelDensity p * legendreValue j p
  have hv : 0 < profileFrequency j := by unfold profileFrequency; positivity
  unfold spatialAbelLegendreCoefficient
  rw [profileXi_eq_legendreValue]
  change 2 * (π * profileFrequency j ^ 2 * J) / (π * profileFrequency j) =
    sqrt (2*(j:ℝ)+1) * J * sqrt (2*(j:ℝ)+1)
  calc
    _ = 2 * profileFrequency j * J := by field_simp [pi_ne_zero,hv.ne']
    _ = _ := by
      have hn : 0 ≤ 2*(j:ℝ)+1 := by positivity
      rw [show sqrt (2*(j:ℝ)+1) * J * sqrt (2*(j:ℝ)+1) =
        sqrt (2*(j:ℝ)+1)^2*J by ring, sq_sqrt hn]
      unfold profileFrequency
      ring

private theorem spatialAbelLegendreMap_hasSum
    (hXi : Summable (fun j => |profileXi j| / profileFrequency j)) :
    HasSum spatialAbelLegendreMap spatialAbelDensityMap := by
  have hVolume : (volume : Measure LegendreInterval).IsOpenPosMeasure := legendreInterval_isOpenPosMeasure
  have hSummable : Summable spatialAbelLegendreMap :=
    Summable.of_norm_bounded (spatialAbelLegendreCoefficient_summable hXi) spatialAbelLegendreMap_norm
  apply ContinuousMap.hasSum_of_hasSum_Lp (p:=2) (μ := (volume : Measure LegendreInterval)) (𝕜:=ℝ) hSummable
  have he : ((ContinuousMap.toLp 2 volume ℝ) ∘ spatialAbelLegendreMap) = fun j =>
      legendreHilbertBasis.repr (ContinuousMap.toLp 2 volume ℝ spatialAbelDensityMap) j •
        legendreHilbertBasis j := funext spatialAbelLegendreMap_toLp
  rw [he]
  exact legendreHilbertBasis.hasSum_repr (ContinuousMap.toLp 2 volume ℝ spatialAbelDensityMap)

theorem spatialAbelLegendre_hasSum
    (hXi : Summable (fun j => |profileXi j| / profileFrequency j))
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    HasSum (fun j => spatialAbelLegendreCoefficient j * legendreValue j p) (profileAbelDensity p) :=
  (ContinuousMap.evalCLM ℝ (⟨p,hp⟩ : LegendreInterval)).hasSum (spatialAbelLegendreMap_hasSum hXi)

theorem spatialAbelLegendre_uniform
    (hXi : Summable (fun j => |profileXi j| / profileFrequency j)) :
    TendstoUniformlyOn
      (fun N p => ∑ j ∈ Finset.range N, spatialAbelLegendreCoefficient j * legendreValue j p)
      profileAbelDensity atTop (Icc (0:ℝ) 1) := by
  apply (tendstoUniformlyOn_tsum_nat (spatialAbelLegendreCoefficient_summable hXi) ?_).congr_right
  · exact fun p hp => (spatialAbelLegendre_hasSum hXi hp).tsum_eq
  · intro j p hp
    rw [norm_mul,Real.norm_eq_abs (spatialAbelLegendreCoefficient j)]
    exact mul_le_of_le_one_right (abs_nonneg _) (spatialNormal_legendre_norm_le_one j hp)

end
end PersymmetricExtremals.Chains.SineContinuum
