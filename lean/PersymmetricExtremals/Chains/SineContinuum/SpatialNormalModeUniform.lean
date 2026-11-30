import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalModeSummation
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalModeReflection
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalWeightMonotonicity

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory StringMeasure
open scoped Interval

noncomputable section

theorem spatialNormal_mode_bracket_bounds (j : ℕ) {s : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (half : s≤1/2) :
    let J := spatialNormalSummationWeight
    let F := spatialNormalProduct
    let L := legendreValue j
    let T := spatialWeight s^2*F s*(L s)^2
    let I := ∫ p in Ioo (0:ℝ) s, deriv J p*(L p)^2/F p
    0≤T ∧ T≤J s ∧ 0≤I ∧ I≤J s := by
  dsimp only
  let J := spatialNormalSummationWeight
  let F := spatialNormalProduct
  let L := legendreValue j
  let K (p : ℝ) := (L p)^2/F p
  have hK (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) : 0≤K p ∧ K p≤1 := by
    have hF := spatialNormalProduct_ge_one hp
    have hL := spatialNormal_legendre_norm_le_one j (Ioo_subset_Icc_self hp)
    have hLs : (L p)^2≤1 := (sq_le_one_iff_abs_le_one _).2 hL
    exact ⟨div_nonneg (sq_nonneg _) (zero_le_one.trans hF),
      (div_le_one₀ (zero_lt_one.trans_le hF)).2 (hLs.trans hF)⟩
  have hC : ContinuousOn J (Icc (0:ℝ) s) :=
    spatialNormalSummationWeight_continuousOn.mono (Icc_subset_Icc_right hs.2.le)
  have hD (p : ℝ) (hp : p∈Ioo (0:ℝ) s) : HasDerivAt J (deriv J p) p :=
    (spatialNormalSummationWeight_hasDerivAt ⟨hp.1,hp.2.trans hs.2⟩).differentiableAt.hasDerivAt
  have hPos (p : ℝ) (hp : p∈Ioo (0:ℝ) s) : 0≤deriv J p :=
    spatialNormalSummationWeight_derivative_nonneg ⟨hp.1,hp.2.trans hs.2⟩ (hp.2.le.trans half)
  have hIoc : IntegrableOn (deriv J) (Ioc (0:ℝ) s) volume :=
    intervalIntegral.integrableOn_deriv_of_nonneg hC hD hPos
  have hI : IntegrableOn (deriv J) (Ioo (0:ℝ) s) volume := hIoc.mono_set Ioo_subset_Ioc_self
  have hCK : ContinuousOn K (Ioo (0:ℝ) s) := by
    have hL : Continuous L := (shifted j).continuous
    have hF : ContinuousOn F (Ioo (0:ℝ) s) := fun _ hp =>
      (spatialNormalProduct_hasDerivAt ⟨hp.1,hp.2.trans hs.2⟩).continuousAt.continuousWithinAt
    exact ((hL.continuousOn).pow 2).div hF fun _ hp =>
      (zero_lt_one.trans_le (spatialNormalProduct_ge_one ⟨hp.1,hp.2.trans hs.2⟩)).ne'
  let Q (p : ℝ) := deriv J p*K p
  have hQ (p : ℝ) (hp : p∈Ioo (0:ℝ) s) : 0≤Q p ∧ Q p≤deriv J p := by
    have hk := hK p ⟨hp.1,hp.2.trans hs.2⟩
    exact ⟨mul_nonneg (hPos p hp) hk.1,mul_le_of_le_one_right (hPos p hp) hk.2⟩
  have hIQ : IntegrableOn Q (Ioo (0:ℝ) s) volume := by
    refine hI.mono' (hI.aestronglyMeasurable.mul (hCK.aestronglyMeasurable measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    rw [Real.norm_of_nonneg (hQ p hp).1]
    exact (hQ p hp).2
  have hJ0 : J 0=0 := by simp [J,spatialNormalSummationWeight,spatialWeight]
  have hIJ : (∫ p in Ioo (0:ℝ) s, deriv J p)=J s := by
    have hIt : IntervalIntegrable (deriv J) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).2 hIoc
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hC hD hIt
    simpa only [intervalIntegral.integral_of_le hs.1.le,integral_Ioc_eq_integral_Ioo,hJ0,sub_zero] using h
  have hFF := spatialNormalProduct_ge_one hs
  have hJJ : 0≤J s := by unfold J spatialNormalSummationWeight; positivity
  have hJK : J s*K s=spatialWeight s^2*F s*(L s)^2 := by
    change spatialWeight s^2*(F s)^2*((L s)^2/F s)=_
    field_simp [show F s≠0 by linarith]
  have hInt : (∫ p in Ioo (0:ℝ) s, Q p)= ∫ p in Ioo (0:ℝ) s, deriv J p*(L p)^2/F p := by
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by unfold Q K; ring
  rw [← hJK,← hInt]
  refine ⟨mul_nonneg hJJ (hK s hs).1,mul_le_of_le_one_right hJJ (hK s hs).2,?_,?_⟩
  · exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun p hp => (hQ p hp).1)
  · exact (integral_mono_ae hIQ hI ((ae_restrict_mem measurableSet_Ioo).mono fun p hp => (hQ p hp).2)).trans_eq hIJ

/-- The weighted Wronskian product and the mode input are bounded uniformly in the parameter. -/
theorem spatialNormal_mode_uniform_bound (j : ℕ) {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    let A (p : ℝ) := spatialWeight p^4*spatialNormalWronskian hypergeometricF j p*
      spatialNormalWronskian spatialNormalF₂ j p
    ‖A s‖≤(profileFrequency j)^2*spatialNormalSummationWeight s ∧
    ‖spatialNormalModeInput j s‖≤2*(profileFrequency j)^2 := by
  dsimp only
  let A (p : ℝ) := spatialWeight p^4*spatialNormalWronskian hypergeometricF j p*
    spatialNormalWronskian spatialNormalF₂ j p
  let J := spatialNormalSummationWeight
  let F := spatialNormalProduct
  let L := legendreValue j
  let ν := profileFrequency j
  have hL (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) (half : p≤1/2) : ‖A p‖≤ν^2*J p := by
    have h := spatialNormal_mode_bracket_bounds j hp half
    dsimp only at h
    have hA := spatialNormal_mode_summation_integral j hp
    dsimp only at hA
    unfold A ν J
    rw [hA,norm_mul,norm_neg,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [abs_le]
    exact ⟨by linarith only [h.1,h.2.2.2],by linarith only [h.2.1,h.2.2.1]⟩
  have hAB : ‖A s‖≤ν^2*J s := by
    by_cases half : s≤1/2
    · exact hL s hs half
    · have hr : A (1-s)=A s := spatialNormal_mode_wronskian_product_reflect j hs
      have hJ : J (1-s)=J s := by
        dsimp only [J]
        rw [spatialNormalSummationWeight_eq_ZOne,spatialZOne_reflect,← spatialNormalSummationWeight_eq_ZOne]
      have h := hL (1-s) (reflect_mem hs) (by linarith)
      simpa only [hr,hJ] using h
  refine ⟨hAB,?_⟩
  have hF := spatialNormalProduct_ge_one hs
  have hP : 0<F s := zero_lt_one.trans_le hF
  have hw : 0<spatialWeight s := bridgeWeight_pos hs
  have hJ : 0<J s := by unfold J spatialNormalSummationWeight; positivity
  have hSq : (L s)^2≤1 := (sq_le_one_iff_abs_le_one _).2
    (spatialNormal_legendre_norm_le_one j (Ioo_subset_Icc_self hs))
  have hFirst : ‖ν^2*(L s)^2/F s‖≤ν^2 := by
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hP.le)]
    exact (div_le_self (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hF).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hSq (sq_nonneg ν))
  have hSecond : ‖A s/J s‖≤ν^2 := by
    rw [norm_div,Real.norm_of_nonneg hJ.le]
    exact (div_le_iff₀ hJ).2 hAB
  have hRat : A s/J s=spatialWeight s^2*spatialNormalWronskian hypergeometricF j s*
      spatialNormalWronskian spatialNormalF₂ j s/(F s)^2 := by
    unfold A J spatialNormalSummationWeight
    change _=spatialWeight s^2*spatialNormalWronskian hypergeometricF j s*
      spatialNormalWronskian spatialNormalF₂ j s/(spatialNormalProduct s)^2
    field_simp [hw.ne',hP.ne']
  change ‖ν^2*(L s)^2/F s-spatialWeight s^2*spatialNormalWronskian hypergeometricF j s*
    spatialNormalWronskian spatialNormalF₂ j s/(F s)^2‖≤2*ν^2
  rw [← hRat]
  exact (norm_sub_le _ _).trans ((add_le_add hFirst hSecond).trans_eq (by ring))

end
end PersymmetricExtremals.Chains.SineContinuum
