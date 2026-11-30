import PersymmetricExtremals.Chains.SineContinuum.AxisKernelXiNomeBounds
import PersymmetricExtremals.Chains.SineContinuum.AxisRNomeEstimates
import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineBounds
import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelSharpDecay
import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelDecayIntegrals
import PersymmetricExtremals.Chains.SineContinuum.ProfileXiFactorization
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalSpectralWeights

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

/-- The two Heine bounds for the squared Legendre weight. -/
theorem axisLegendreW_heine_bounds (n : ℕ) {u : ℝ} (hu : 0 < u) :
    let ν := (n:ℝ)+1/2
    axisLegendreW n u ≤ π/(2*ν)*exp (-(2*ν*u)) ∧
      axisLegendreW n u ≤ 4*sinh u*(1+max (log (1/(ν*u))) 0)^2 := by
  intro ν
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hs := sinh_pos_iff.mpr hu
  have hQ0 := (realLegendreQ_cosh_pos n hu).le
  rw [axisLegendreW_formula n hu]
  constructor
  · have hQ := realLegendreQ_heine_gaussian_bound n hu
    change realLegendreQ n (cosh u) ≤ exp (-ν*u)*sqrt (π/(2*ν*sinh u)) at hQ
    have hQ2 := pow_le_pow_left₀ hQ0 hQ 2
    rw [mul_pow, sq_sqrt (by positivity : 0 ≤ π/(2*ν*sinh u)), ← exp_nat_mul] at hQ2
    calc sinh u*realLegendreQ n (cosh u)^2
        ≤ sinh u*(exp ((2:ℕ)*(-ν*u))*(π/(2*ν*sinh u))) := mul_le_mul_of_nonneg_left hQ2 hs.le
      _ = π/(2*ν)*exp (-(2*ν*u)) := by
        rw [show ((2:ℕ):ℝ)*(-ν*u) = -(2*ν*u) by push_cast; ring]
        field_simp
  · have hQ := (realLegendreQ_heine_log_bound n hu).2.2.2
    change realLegendreQ n (cosh u) ≤ 2*(1+legendreLogPlus (1/(ν*u))) at hQ
    have hQ2 := pow_le_pow_left₀ hQ0 hQ 2
    unfold legendreLogPlus at hQ2
    calc sinh u*realLegendreQ n (cosh u)^2
        ≤ sinh u*(2*(1+max (log (1/(ν*u))) 0))^2 := mul_le_mul_of_nonneg_left hQ2 hs.le
      _ = 4*sinh u*(1+max (log (1/(ν*u))) 0)^2 := by ring

theorem axisXiZero_abs_le (u : ℝ) :
    |axisXiZero u| ≤ |axisXi u|+2*|deriv axisR u| := by
  have h := axisXi_eq_zero_add u
  have hm : |max (deriv axisR u) 0| ≤ |deriv axisR u| := by
    rcases le_total (deriv axisR u) 0 with h0 | h0
    · rw [max_eq_right h0, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left h0]
  calc |axisXiZero u| = |axisXi u-2*max (deriv axisR u) 0| := by rw [h]; ring_nf
    _ ≤ |axisXi u|+|2*max (deriv axisR u) 0| := abs_sub _ _
    _ ≤ |axisXi u|+2*|deriv axisR u| := by
      rw [abs_mul, abs_two]; linarith only [hm]

theorem axis_log_2048_lt : log (2048:ℝ) < 8 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have h2 : (2.7:ℝ)^8 ≤ exp 1^8 := pow_le_pow_left₀ (by norm_num) (by linarith only [h]) 8
  calc (2048:ℝ) < 2.7^8 := by norm_num
    _ ≤ exp 1^8 := h2
    _ = exp 8 := by rw [← exp_nat_mul]; norm_num

theorem axis_log_128_lt : log (128:ℝ) < 5 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have h2 : (2.7:ℝ)^5 ≤ exp 1^5 := pow_le_pow_left₀ (by norm_num) (by linarith only [h]) 5
  calc (128:ℝ) < 2.7^5 := by norm_num
    _ ≤ exp 1^5 := h2
    _ = exp 5 := by rw [← exp_nat_mul]; norm_num

/-- The small side: below the nome cutoff. -/
theorem axisKernel_small_bound {u : ℝ} (hu : 0 < u) (hb : u ≤ axisUB) :
    |axisXiZero u|+|deriv axisR u| ≤ axisEll u^2*(1920/u+99*sinh axisUB) ∧
      axisEll u ≤ 16-2*log u := by
  obtain ⟨hl, _, ha128, haS, hSa⟩ := axis_q_boundary_geometry hu hb
  have ha := (axisA_pos hu).1
  have hXi := axisXi_small_nome_bound hu hb
  have hR := (axisR_q_boundary_estimates hu hb).2.1
  have hsu : u ≤ sinh u := Real.self_le_sinh_iff.mpr hu.le
  have hS : sinh u ≤ sinh axisUB := sinh_le_sinh.mpr hb
  set l := axisEll u
  set a := axisAOne u
  have hXi' : |axisXi u| ≤ 1920*l^2/u := by
    rw [abs_mul, abs_of_pos ha] at hXi
    have h1 : |axisXi u| ≤ 120*l^2/a := (le_div_iff₀ ha).mpr (by linarith only [hXi])
    have h2 : 120*l^2/a ≤ 1920*l^2/u := by
      rw [div_le_div_iff₀ ha hu]
      nlinarith [sq_nonneg l, hSa, hsu]
    exact h1.trans h2
  have hR' : |deriv axisR u| ≤ 33*sinh axisUB*l^2 := by
    refine hR.trans ?_
    have := mul_le_mul_of_nonneg_right (haS.trans hS) (sq_nonneg l)
    nlinarith [this]
  refine ⟨?_, ?_⟩
  · have h0 := axisXiZero_abs_le u
    have : 1920*l^2/u = l^2*(1920/u) := by ring
    nlinarith [h0, hXi', hR', this]
  · -- e^{l/2} ≤ 128/a ≤ 2048/u
    have he : exp (l/2) ≤ 2048/u := by
      have h1 : a*exp (l/2) ≤ 128 := by
        have := ha128
        rw [exp_neg] at this
        have hp := exp_pos (l/2)
        rw [le_mul_inv_iff₀ hp] at this
        linarith only [this]
      rw [le_div_iff₀ hu]
      nlinarith [exp_pos (l/2), hSa, hsu]
    have hl2 : l/2 ≤ log (2048/u) := by
      rw [← exp_le_exp, exp_log (by positivity)]
      exact he
    rw [log_div (by norm_num) hu.ne'] at hl2
    linarith only [hl2, axis_log_2048_lt]

/-- The large side: above the nome cutoff. -/
theorem axisKernel_large_bound {u : ℝ} (hu : 0 < u) (hb : axisUB ≤ u) :
    |axisXiZero u|+|deriv axisR u| ≤ 524*axisTailT u^4 ∧ 0 ≤ axisTailT u ∧
      axisTailT u ≤ 5+u := by
  obtain ⟨ht, _, ha₁, _, hinv⟩ := axis_rho_boundary_geometry hu hb
  have hXi := axisXi_large_nome_bound hu hb
  have hR := (axisR_rho_boundary_estimates hu hb).2.1
  set t := axisTailT u
  have hXi' : |axisXi u| ≤ 500*t^4 := by
    rw [abs_mul, abs_of_pos (by linarith only [ha₁])] at hXi
    nlinarith [abs_nonneg (axisXi u)]
  have h0 := axisXiZero_abs_le u
  refine ⟨by linarith only [h0, hXi', hR], by linarith only [ht], ?_⟩
  have hs := sinh_pos_iff.mpr hu
  have h1 : exp t ≤ 256*sinh u := by
    rw [inv_le_iff_one_le_mul₀ hs] at hinv
    have hE : exp t*exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    nlinarith [hinv, hE, exp_pos t, exp_pos (-t)]
  have h2 : sinh u ≤ exp u/2 := by
    rw [sinh_eq]
    linarith only [exp_pos (-u)]
  have h3 : t ≤ log 128+u := by
    rw [← exp_le_exp, exp_add, exp_log (by norm_num)]
    linarith only [h1, h2]
  linarith only [h3, axis_log_128_lt]

/-- The kernel bounds at the origin and at infinity. -/
theorem axisXiZero_deriv_R_bounds : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u →
    (u ≤ 1 → |axisXiZero u|+|deriv axisR u| ≤ C*(1+log u⁻¹)^2/u) ∧
    (1 ≤ u → |axisXiZero u|+|deriv axisR u| ≤ C*(1+u)^4) := by
  set S := sinh axisUB
  have hS : 0 ≤ S := (sinh_pos_iff.mpr axisUB_pos).le
  set C := 256*(1920+99*S)+524*6^4
  refine ⟨C, by positivity, fun u hu => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · have hL : 0 ≤ log u⁻¹ := log_nonneg (one_le_inv_iff₀.mpr ⟨hu, h1⟩)
    have hlog : -log u = log u⁻¹ := (log_inv u).symm
    rcases le_total u axisUB with hb | hb
    · obtain ⟨hK, hl⟩ := axisKernel_small_bound hu hb
      have hl0 : 0 ≤ axisEll u := by linarith only [(axis_q_boundary_geometry hu hb).1]
      have hl' : axisEll u ≤ 16*(1+log u⁻¹) := by linarith only [hl, hlog, hL]
      have hl2 : axisEll u^2 ≤ 256*(1+log u⁻¹)^2 := by nlinarith [hl', hl0]
      have hB : 1920/u+99*S ≤ (1920+99*S)/u := by
        rw [add_div]
        have : 99*S ≤ 99*S/u := le_div_self (by positivity) hu h1
        linarith only [this]
      calc |axisXiZero u|+|deriv axisR u| ≤ axisEll u^2*(1920/u+99*S) := hK
        _ ≤ (256*(1+log u⁻¹)^2)*((1920+99*S)/u) :=
          mul_le_mul hl2 hB (by positivity) (by positivity)
        _ = 256*(1920+99*S)*(1+log u⁻¹)^2/u := by ring
        _ ≤ C*(1+log u⁻¹)^2/u := by
          apply div_le_div_of_nonneg_right _ hu.le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simp only [C]; nlinarith
    · obtain ⟨hK, ht0, ht⟩ := axisKernel_large_bound hu hb
      have ht4 : axisTailT u^4 ≤ 6^4 := pow_le_pow_left₀ ht0 (by linarith only [ht, h1]) 4
      have hq : 1 ≤ (1+log u⁻¹)^2/u := by
        rw [le_div_iff₀ hu]
        nlinarith [hL]
      calc |axisXiZero u|+|deriv axisR u| ≤ 524*axisTailT u^4 := hK
        _ ≤ 524*6^4 := by linarith only [ht4]
        _ ≤ C := by simp only [C]; nlinarith
        _ ≤ C*((1+log u⁻¹)^2/u) := le_mul_of_one_le_right (by positivity) hq
        _ = C*(1+log u⁻¹)^2/u := by ring
  · rcases le_total u axisUB with hb | hb
    · obtain ⟨hK, hl⟩ := axisKernel_small_bound hu hb
      have hl0 : 0 ≤ axisEll u := by linarith only [(axis_q_boundary_geometry hu hb).1]
      have hlogu : 0 ≤ log u := log_nonneg h1
      have hl2 : axisEll u^2 ≤ 256 := by nlinarith [hl, hl0]
      have hB : 1920/u+99*S ≤ 1920+99*S := by
        have : 1920/u ≤ 1920 := div_le_self (by norm_num) h1
        linarith only [this]
      have hp : 1 ≤ (1+u)^4 := one_le_pow₀ (by linarith only [hu])
      calc |axisXiZero u|+|deriv axisR u| ≤ axisEll u^2*(1920/u+99*S) := hK
        _ ≤ 256*(1920+99*S) := mul_le_mul hl2 hB (by positivity) (by norm_num)
        _ ≤ C := by simp only [C]; nlinarith
        _ ≤ C*(1+u)^4 := le_mul_of_one_le_right (by positivity) hp
    · obtain ⟨hK, ht0, ht⟩ := axisKernel_large_bound hu hb
      have ht4 : axisTailT u^4 ≤ (5*(1+u))^4 :=
        pow_le_pow_left₀ ht0 (by linarith only [ht, hu]) 4
      calc |axisXiZero u|+|deriv axisR u| ≤ 524*axisTailT u^4 := hK
        _ ≤ 524*(5*(1+u))^4 := by linarith only [ht4]
        _ = 524*5^4*(1+u)^4 := by ring
        _ ≤ C*(1+u)^4 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simp only [C]; nlinarith

/-- The coefficient bound in the integer index for `n ≥ 1`. -/
theorem profileXi_integer_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    |profileXi n| ≤ C*(1+log n)^2/n := by
  obtain ⟨C₀, hC₀, hPairing⟩ := spatialAbelDecay_cutoff_pairing
  obtain ⟨K, hK, hb⟩ := spatialAbel_profileXi_logarithmic_bound_of_pairing hC₀ hPairing
  refine ⟨4*K, by positivity, fun n hn => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith only [hn']
  set ν := profileFrequency n
  have hν : ν = n+1/2 := rfl
  have hν0 : 0 < ν := by rw [hν]; linarith only [hn0]
  have hlogn : 0 ≤ log (n:ℝ) := log_nonneg hn'
  have hlogν0 : 0 ≤ log ν := log_nonneg (by rw [hν]; linarith only [hn'])
  have hlogν : log ν ≤ 1+log n := by
    have h2 : ν ≤ 2*n := by rw [hν]; linarith only [hn']
    have := log_le_log hν0 h2
    rw [log_mul (by norm_num) hn0.ne'] at this
    have hl2 : log (2:ℝ) ≤ 1 := by
      have := Real.log_two_lt_d9; linarith only [this]
    linarith only [this, hl2]
  have hsq : (1+log ν)^2 ≤ 4*(1+log n)^2 := by nlinarith [hlogν, hlogν0, hlogn]
  calc |profileXi n| ≤ K*(1+log ν)^2/ν := hb n
    _ ≤ K*(4*(1+log n)^2)/ν := by gcongr
    _ ≤ K*(4*(1+log n)^2)/n := by
        apply div_le_div_of_nonneg_left (by positivity) hn0 (by rw [hν]; linarith only)
    _ = 4*K*(1+log n)^2/n := by ring

/-- The three coefficient sequences tend to zero. -/
theorem profile_coefficients_tendsto :
    Tendsto profileXi atTop (𝓝 0) ∧ Tendsto profileXiTilde atTop (𝓝 0) ∧
      Tendsto profileOmega atTop (𝓝 0) :=
  ⟨spatialAbel_profileXi_tendsto_zero, profileXiTilde_tendsto_zero,
    spatialNormal_profileOmega_tendsto spatialAbel_profileXi_tendsto_zero⟩

end
end PersymmetricExtremals.Chains.SineContinuum
