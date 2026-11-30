import PersymmetricExtremals.Chains.SineContinuum.AxisNomeRegularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Artanh

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology
noncomputable section

theorem axisEll_strictAntiOn : StrictAntiOn axisEll (Ioi (0 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · intro u hu
    exact (axisEll_hasDerivAt hu).continuousAt.continuousWithinAt
  · intro u hu
    have hu' : 0 < u := by simpa only [isOpen_Ioi.interior_eq, mem_Ioi] using hu
    rw [(axisEll_hasDerivAt hu').deriv]
    exact div_neg_of_neg_of_pos (by norm_num) (axisA_pos hu').1

theorem axisEll_exists_preimage {a : ℝ} (ha : 0 < a) :
    ∃ u > 0, axisEll u = a := by
  have ha' : a/π ∈ Ioi (0 : ℝ) := div_pos ha pi_pos
  rw [← periodRatio_image] at ha'
  obtain ⟨p,hp,hp'⟩ := ha'
  have hs : sqrt p ∈ Ioo (0 : ℝ) 1 := ⟨sqrt_pos.mpr hp.1,
    (sqrt_lt hp.1.le zero_le_one).mpr (by simpa using hp.2)⟩
  let u := 2*artanh (sqrt p)
  have hu : 0 < u := mul_pos (by norm_num) (artanh_pos hs)
  refine ⟨u,hu,?_⟩
  have he : axisLambda u = p := by
    rw [axisLambda, show u/2 = artanh (sqrt p) by dsimp [u]; ring,
      tanh_artanh ⟨by linarith [hs.1], hs.2⟩, sq_sqrt hp.1.le]
  rw [axisEll, he, hp']
  field_simp [pi_ne_zero]

theorem axisEll_image : axisEll '' Ioi (0 : ℝ) = Ioi 0 := by
  apply Subset.antisymm
  · rintro _ ⟨u,hu,rfl⟩
    exact axisEll_pos hu
  · intro a ha
    obtain ⟨u,hu,he⟩ := axisEll_exists_preimage ha
    exact ⟨u,hu,he⟩

theorem axisEll_endpoints :
    Tendsto axisEll (𝓝[>] (0 : ℝ)) atTop ∧ Tendsto axisEll atTop (𝓝 0) := by
  constructor
  · apply tendsto_atTop.2
    intro a
    obtain ⟨u,hu,he⟩ := axisEll_exists_preimage
      (show 0 < max a 1 from zero_lt_one.trans_le (le_max_right a 1))
    filter_upwards [Ioo_mem_nhdsGT hu] with x hx
    exact (le_max_left a 1).trans
      (he ▸ (axisEll_strictAntiOn hx.1 hu hx.2).le)
  · apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact ha.trans (axisEll_pos hx)
    · intro a ha
      obtain ⟨u,hu,he⟩ := axisEll_exists_preimage ha
      filter_upwards [eventually_gt_atTop u] with x hx
      exact he ▸ axisEll_strictAntiOn hu (hu.trans hx) hx

theorem axis_thetaTwo_nome_fourth_root {u : ℝ} (hu : 0 < u) :
    thetaTwoNome (axisNome u) = 2 * (axisNome u) ^ (1/4 : ℝ) * sigma₁ (axisNome u) := by
  have hp := axisLambda_mem hu
  have hq : exp (-π * periodRatio (axisLambda u)) = axisNome u := by
    rw [axisNome, axisEll, neg_mul]
  have hr : exp (-π * periodRatio (axisLambda u) / 4) = (axisNome u) ^ (1/4 : ℝ) := by
    rw [← hq, ← exp_mul]
    congr 1
    ring
  rw [thetaTwoNome, (axis_nome_arguments u).1, thetaTwo_sigma₁ (periodRatio_pos hp), hq, hr]

/-- Logarithmic cutoff of §6.3. -/
def axisEllCutoff : ℝ := 1 + sqrt (1 + π^2)

theorem axisEllCutoff_pos : 0 < axisEllCutoff := by
  unfold axisEllCutoff
  positivity

theorem axisEllCutoff_root : axisEllCutoff^2 - 2*axisEllCutoff - π^2 = 0 := by
  unfold axisEllCutoff
  nlinarith only [sq_sqrt (show 0 ≤ 1+π^2 by positivity)]

/-- The unique positive location of the printed logarithmic cutoff. -/
def axisUB : ℝ := Classical.choose (axisEll_exists_preimage axisEllCutoff_pos)

theorem axisUB_pos : 0 < axisUB :=
  (Classical.choose_spec (axisEll_exists_preimage axisEllCutoff_pos)).1

theorem axisEll_axisUB : axisEll axisUB = axisEllCutoff :=
  (Classical.choose_spec (axisEll_exists_preimage axisEllCutoff_pos)).2

theorem axisUB_unique {u : ℝ} (hu : 0 < u) (he : axisEll u = axisEllCutoff) :
    u = axisUB :=
  axisEll_strictAntiOn.injOn hu axisUB_pos (he.trans axisEll_axisUB.symm)

theorem axisEllCutoff_lower : 429/100 < axisEllCutoff := by
  unfold axisEllCutoff
  have hsq := sq_sqrt (show 0 ≤ 1+π^2 by positivity)
  have hπ : (3.14:ℝ)^2 < π^2 := pow_lt_pow_left₀ pi_gt_d2 (by norm_num) (by norm_num)
  have hsmall : (329/100 : ℝ) < sqrt (1+π^2) := by
    apply (sq_lt_sq₀ (by norm_num) (sqrt_nonneg _)).mp
    rw [hsq]
    nlinarith only [hπ]
  linarith only [hsmall]

theorem axisEllCutoff_unique_pos {x : ℝ} (hx : 0 < x) (he : x^2 - 2*x - π^2 = 0) :
    x = axisEllCutoff := by
  have hB := axisEllCutoff_lower
  have hm : (x-axisEllCutoff)*(x+axisEllCutoff-2) = 0 := by
    linear_combination he - axisEllCutoff_root
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (by linarith))

theorem axisPeriod_cutoff_identity : π^2/axisEllCutoff = axisEllCutoff-2 := by
  apply (div_eq_iff axisEllCutoff_pos.ne').mpr
  linear_combination -axisEllCutoff_root

theorem axisEllCutoff_exp_bound : exp (-axisEllCutoff) < 1/72 := by
  have h : (72 : ℝ) < exp (429/100) := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (x := 429/100) (by norm_num) 12)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  rw [exp_neg, one_div, inv_lt_inv₀ (exp_pos _) (by norm_num)]
  exact h.trans (exp_lt_exp.mpr axisEllCutoff_lower)

theorem axisComplementCutoff_exp_bound : exp (2-axisEllCutoff) < 51/500 := by
  have h : (500/51 : ℝ) < exp (229/100) := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (x := 229/100) (by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  rw [show 2-axisEllCutoff = -(axisEllCutoff-2) by ring, exp_neg]
  have hc : (0 : ℝ) < 500/51 := by norm_num
  rw [show (51/500 : ℝ) = (500/51 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ (exp_pos _) hc]
  exact h.trans (exp_lt_exp.mpr (by linarith only [axisEllCutoff_lower]))

theorem axisPeriod_cutoff_lower : 1/sqrt 2 < π/axisEllCutoff := by
  have hπ : π^2 < (3.15:ℝ)^2 := pow_lt_pow_left₀ pi_lt_d2 pi_pos.le (by norm_num)
  have hπ' : (3:ℝ)^2 < π^2 := pow_lt_pow_left₀ pi_gt_three (by norm_num) (by norm_num)
  have hEll : axisEllCutoff < 9/2 := by
    by_contra! hn
    have hmul := mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ axisEllCutoff+5/2 from add_nonneg axisEllCutoff_pos.le (by norm_num))
    nlinarith only [hmul, hπ, axisEllCutoff_root]
  have hsr : 0 < sqrt (2:ℝ) := sqrt_pos.mpr (by norm_num)
  have hs : axisEllCutoff < π*sqrt 2 := by
    apply (sq_lt_sq₀ axisEllCutoff_pos.le (mul_nonneg pi_pos.le hsr.le)).mp
    rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith only [axisEllCutoff_root, hEll, hπ']
  apply (lt_div_iff₀ axisEllCutoff_pos).mpr
  calc
    _ = axisEllCutoff/sqrt 2 := by ring
    _ < _ := (div_lt_iff₀ hsr).mpr hs

theorem axis_small_cutoff_iff {u : ℝ} (hu : 0 < u) :
    u ≤ axisUB ↔ axisNome u ≤ exp (-axisEllCutoff) := by
  rw [axisNome, exp_le_exp, neg_le_neg_iff, ← axisEll_axisUB]
  exact (axisEll_strictAntiOn.le_iff_ge axisUB_pos hu).symm

theorem axis_complement_cutoff_iff {u : ℝ} (hu : 0 < u) :
    axisUB ≤ u ↔ π^2/axisEllCutoff ≤ π * axisPeriod u := by
  rw [(axisNome_period_relations hu).1, show π*(π/axisEll u) = π^2/axisEll u by ring]
  rw [div_le_div_iff_of_pos_left (pow_pos pi_pos 2) axisEllCutoff_pos (axisEll_pos hu)]
  rw [← axisEll_axisUB]
  exact (axisEll_strictAntiOn.le_iff_ge hu axisUB_pos).symm

theorem axisComplementNome_le_cutoff_exp {u : ℝ} (hu : 0 < u) (hB : axisUB ≤ u) :
    axisComplementNome u ≤ exp (2-axisEllCutoff) := by
  have ha := (axis_complement_cutoff_iff hu).mp hB
  rw [axisPeriod_cutoff_identity] at ha
  rw [axisComplementNome, exp_le_exp]
  linarith only [ha]

theorem axis_complement_cutoff {u : ℝ} (hu : 0 < u) (hB : axisUB ≤ u) :
    axisComplementNome u < 51/500 ∧
    axisComplementNome u ^ 2 < 1/96 ∧
    π * axisPeriod u ≥ π^2/axisEllCutoff ∧
    axisPeriod u > 1/sqrt 2 := by
  have ha := (axis_complement_cutoff_iff hu).mp hB
  have hs : π/axisEllCutoff ≤ axisPeriod u := by
    apply (le_of_mul_le_mul_left ?_ pi_pos)
    simpa only [← mul_div_assoc, ← pow_two] using ha
  have hr := axisComplementNome_le_cutoff_exp hu hB
  have hr' := hr.trans_lt axisComplementCutoff_exp_bound
  refine ⟨hr', ?_, ha, axisPeriod_cutoff_lower.trans_le hs⟩
  have hrsq : axisComplementNome u ^ 2 < (51/500 : ℝ)^2 :=
    pow_lt_pow_left₀ hr' (exp_pos _).le (by norm_num)
  exact hrsq.trans (by norm_num)

end
end PersymmetricExtremals.Chains.SineContinuum
