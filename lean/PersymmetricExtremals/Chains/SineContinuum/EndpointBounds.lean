import PersymmetricExtremals.Chains.SineContinuum.Wronskian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Quantitative endpoint bounds for the zero-energy solutions, from the no-logarithm
normalization.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The limit `Tendsto (fun t => l
t^2/t) (𝓝[>] (0:ℝ)) (𝓝 π)`.
-/
theorem l_square_boundary : Tendsto (fun t => l t^2/t) (𝓝[>] (0:ℝ)) (𝓝 π) := by
  have ht := l_boundary.pow 2
  rw [sq_sqrt pi_pos.le] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [div_pow,sq_sqrt (show 0 ≤ t from ht.le)]

/-- Quantitative endpoint bounds for `l²`, from the no-logarithm normalization.

Existence: `∃ b ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) b, (π/2)*t ≤
l t^2 ∧ l t^2 ≤ 2*π*t`.
-/
theorem exists_endpoint_bounds : ∃ b ∈ Ioo (0:ℝ) 1,
    ∀ t ∈ Ioc (0:ℝ) b, (π/2)*t ≤ l t^2 ∧ l t^2 ≤ 2*π*t := by
  have hlo := l_square_boundary.eventually_const_lt (by linarith [pi_pos] : π/2 < π)
  have hhi := l_square_boundary.eventually_lt_const (by linarith [pi_pos] : π < 2*π)
  obtain ⟨a,ha,hbounds⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlo.and hhi)
  let b := min a 1/2
  have hmin : 0 < min a 1 := lt_min ha (by norm_num)
  have hb : b ∈ Ioo (0:ℝ) 1 := by dsimp [b]; constructor <;> nlinarith [min_le_right a (1:ℝ)]
  refine ⟨b,hb,?_⟩
  intro t ht
  have hta : t < a := lt_of_le_of_lt ht.2 (by dsimp [b]; nlinarith [min_le_left a (1:ℝ)])
  have h := hbounds ⟨ht.1,hta⟩
  exact ⟨((lt_div_iff₀ ht.1).mp h.1).le,((div_lt_iff₀ ht.1).mp h.2).le⟩

/-- The ratio `r t / l t` of the right and left zero-energy solutions. -/
def ratio (t : ℝ) : ℝ := r t/l t
/-- The ratio corrected by the logarithmic term `c log t`. -/
def correctedRatio (c t : ℝ) : ℝ := ratio t+c*log t

/-- The derivative `HasDerivAt ratio (-2/l t^2) t`. -/
theorem ratio_derivative {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt ratio (-2/l t^2) t := by
  have hd := (r_derivative ht).div (l_derivative ht) (l_positive ht).ne'
  convert hd using 1
  · funext u; rfl
  · change -2/l t^2=(r₁ t*l t-r t*l₁ t)/l t^2
    congr 1
    have hw := wronskian_eq_two ht
    dsimp [wronskian] at hw
    linear_combination hw

/-- The derivative `HasDerivAt (correctedRatio c) (-2/l t^2+c/t) t`. -/
theorem correctedRatio_derivative (c : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (correctedRatio c) (-2/l t^2+c/t) t := by
  have hd := (ratio_derivative ht).add ((hasDerivAt_log ht.1.ne').const_mul c)
  convert hd using 1
  · funext u; rfl
  · ring

/-- The uniform statement `∀ t ∈ Ioc (0:ℝ) b, correctedRatio (1/π)
b-(1/π)*log t ≤ ratio t ∧ ratio t ≤ correctedRatio (4/π) b-(4/π)*log t`.
-/
theorem ratio_log_bounds {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1)
    (hbound : ∀ t ∈ Ioc (0:ℝ) b, (π/2)*t ≤ l t^2 ∧ l t^2 ≤ 2*π*t) :
    ∀ t ∈ Ioc (0:ℝ) b,
      correctedRatio (1/π) b-(1/π)*log t ≤ ratio t ∧
        ratio t ≤ correctedRatio (4/π) b-(4/π)*log t := by
  have hi {t : ℝ} (ht : t ∈ Ioc (0:ℝ) b) : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_lt hb.2⟩
  have hc (c : ℝ) : ContinuousOn (correctedRatio c) (Ioc (0:ℝ) b) :=
    fun _ ht => (correctedRatio_derivative c (hi ht)).continuousAt.continuousWithinAt
  have hd (c : ℝ) : DifferentiableOn ℝ (correctedRatio c) (interior (Ioc (0:ℝ) b)) :=
    fun _ ht => (correctedRatio_derivative c (hi (interior_subset ht))).differentiableAt.differentiableWithinAt
  have hlo : AntitoneOn (correctedRatio (1/π)) (Ioc (0:ℝ) b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc (0:ℝ) b) (hc _) (hd _)
    intro t ht
    have hm := interior_subset ht
    rw [(correctedRatio_derivative (1/π) (hi hm)).deriv]
    have hp := sq_pos_of_pos (l_positive (hi hm))
    have hv : 1/(π*t) ≤ 2/l t^2 := by
      apply (div_le_div_iff₀ (mul_pos pi_pos hm.1) hp).mpr
      nlinarith [(hbound t hm).2]
    rw [div_div,neg_div]
    linarith
  have hhi : MonotoneOn (correctedRatio (4/π)) (Ioc (0:ℝ) b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc (0:ℝ) b) (hc _) (hd _)
    intro t ht
    have hm := interior_subset ht
    rw [(correctedRatio_derivative (4/π) (hi hm)).deriv]
    have hp := sq_pos_of_pos (l_positive (hi hm))
    have hv : 2/l t^2 ≤ 4/(π*t) := by
      apply (div_le_div_iff₀ hp (mul_pos pi_pos hm.1)).mpr
      nlinarith [(hbound t hm).1]
    rw [div_div,neg_div]
    linarith
  intro t ht
  have hβ : b ∈ Ioc (0:ℝ) b := ⟨hb.1,le_refl b⟩
  have hl := hlo ht hβ ht.2
  have hu := hhi ht hβ ht.2
  dsimp [correctedRatio] at hl hu ⊢
  constructor <;> linarith

end
end PersymmetricExtremals.Chains.SineContinuum
