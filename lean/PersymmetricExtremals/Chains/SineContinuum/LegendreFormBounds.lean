import PersymmetricExtremals.Chains.SineContinuum.LegendreFormModes

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set Filter
open scoped Topology
noncomputable section

private theorem angular_complement_lower {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) :
    (π-s)^2 ≤ π^2 * (1-angularParameter s) := by
  have h := mul_le_sin (x := (π-s)/2) (by linarith [hs.2]) (by linarith [hs.1])
  rw [show (π-s)/2 = π/2-s/2 by ring, sin_pi_div_two_sub] at h
  have h' : (π-s)/π ≤ cos (s/2) := by
    calc
      _ = 2/π*(π/2-s/2) := by ring
      _ ≤ _ := h
  have hsq := pow_le_pow_left₀
    (div_nonneg (sub_nonneg.mpr hs.2.le) pi_pos.le) h' 2
  rw [div_pow] at hsq
  rw [one_sub_angularParameter, mul_comm]
  exact (div_le_iff₀ (pow_pos pi_pos 2)).mp hsq

/-- The three bounds use a single constant, uniform on the whole open interval. -/
theorem leftMode_uniform_derivative_bounds :
    ∃ C > 0, ∀ s ∈ Ioo (0 : ℝ) π,
      |leftFirst s| ≤ C/(π-s) ∧ |leftSecond s| ≤ C/(π-s)^2 ∧
      |leftThird s| ≤ C/(π-s)^3 := by
  let c₁ := π/2
  let c₂ := π/2 + π^3/4
  let c₃ := π^3/2 + 3*π^3/4 + π^5/4
  refine ⟨c₁+c₂+c₃, by dsimp [c₁, c₂, c₃]; positivity, ?_⟩
  intro s hs
  let δ := π-s
  let p := angularParameter s
  let a := parameterFirst p
  let b := parameterSecond p
  let c := parameterThird p
  have hδ : 0 < δ := sub_pos.mpr hs.2
  have hδπ : δ ≤ π := sub_le_self _ hs.1.le
  have hp : p ∈ Ico (0 : ℝ) 1 := angularParameter_mem ⟨hs.1.le, hs.2⟩
  have hpos := sub_pos.mpr hp.2
  obtain ⟨ha₀, ha, hb₀, hb, hc₀, hc⟩ := parameter_derivative_bounds hp
  have hscale (d k : ℝ) (j : ℕ) (hd : 0 ≤ d) (h : d ≤ k/(1-p)^j) :
      d ≤ k*π^(2*j)/δ^(2*j) := by
    apply (le_div_iff₀ (pow_pos hδ _)).mpr
    have hs' : δ^(2*j) ≤ π^(2*j)*(1-p)^j := by
      simpa only [pow_mul, mul_pow] using
        pow_le_pow_left₀ (sq_nonneg δ) (angular_complement_lower hs) j
    calc
      d*δ^(2*j) ≤ d*(π^(2*j)*(1-p)^j) := mul_le_mul_of_nonneg_left hs' hd
      _ = (d*(1-p)^j)*π^(2*j) := by ring
      _ ≤ k*π^(2*j) := mul_le_mul_of_nonneg_right
        ((le_div_iff₀ (pow_pos hpos _)).mp h) (pow_nonneg pi_pos.le _)
  have ha' : a ≤ π/δ^2 := by
    calc
      a ≤ (1/π)*π^2/δ^2 := hscale a (1/π) 1 ha₀ (by simpa only [pow_one] using ha)
      _ = _ := by field_simp [pi_ne_zero, hδ.ne']
  have hb' : b ≤ π^3/δ^4 := by
    calc
      b ≤ (1/π)*π^4/δ^4 := hscale b (1/π) 2 hb₀ hb
      _ = _ := by field_simp [pi_ne_zero, hδ.ne']
  have hc' : c ≤ 2*π^5/δ^6 := by
    calc
      c ≤ (2/π)*π^6/δ^6 := hscale c (2/π) 3 hc₀ hc
      _ = _ := by field_simp [pi_ne_zero, hδ.ne']
  have hsin := (sin_pos_of_pos_of_lt_pi hs.1 hs.2).le
  have hsinδ : sin s ≤ δ := by simpa [δ, sin_pi_sub] using sin_le hδ.le
  have hFirst : |leftFirst s| ≤ c₁/δ := by
    change |sin s/2*a| ≤ _
    rw [abs_of_nonneg (mul_nonneg (div_nonneg hsin (by norm_num)) ha₀)]
    calc
      _ ≤ δ/2*(π/δ^2) := by gcongr
      _ = _ := by dsimp [c₁]; field_simp [hδ.ne']
  have hSecond : |leftSecond s| ≤ c₂/δ^2 := by
    change |cos s/2*a + (sin s/2)^2*b| ≤ _
    calc
      _ ≤ |cos s/2*a| + |(sin s/2)^2*b| := abs_add_le _ _
      _ = |cos s|/2*a + (sin s/2)^2*b := by
        rw [abs_mul, abs_div, abs_of_nonneg ha₀, abs_of_nonneg
          (mul_nonneg (sq_nonneg _) hb₀)]
        norm_num [a, b]
      _ ≤ 1/2*(π/δ^2)+(δ/2)^2*(π^3/δ^4) := by gcongr; exact abs_cos_le_one _
      _ = _ := by dsimp [c₂]; field_simp [hδ.ne']; ring
  have hThird : |leftThird s| ≤ c₃/δ^3 := by
    change |-(sin s/2)*a+3*(cos s/2)*(sin s/2)*b+(sin s/2)^3*c| ≤ _
    have hsmall : δ/2*(π/δ^2) ≤ π^3/(2*δ^3) := by
      have hδsq := pow_le_pow_left₀ hδ.le hδπ 2
      field_simp [hδ.ne']
      exact hδsq
    calc
      _ ≤ |-(sin s/2)*a| + |3*(cos s/2)*(sin s/2)*b| + |(sin s/2)^3*c| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = (sin s/2)*a + 3*(|cos s|/2)*(sin s/2)*b + (sin s/2)^3*c := by
        rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hsin (by norm_num)),
          abs_of_nonneg ha₀, abs_of_nonneg (mul_nonneg (pow_nonneg
            (div_nonneg hsin (by norm_num)) _) hc₀)]
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_nonneg hb₀,
          abs_of_nonneg (div_nonneg hsin (by norm_num))]
        norm_num [a, b, c]
      _ ≤ δ/2*(π/δ^2)+3*(1/2)*(δ/2)*(π^3/δ^4)+(δ/2)^3*(2*π^5/δ^6) := by
        gcongr
        exact abs_cos_le_one _
      _ ≤ π^3/(2*δ^3)+3*(1/2)*(δ/2)*(π^3/δ^4)+(δ/2)^3*(2*π^5/δ^6) :=
        add_le_add (add_le_add hsmall le_rfl) le_rfl
      _ = _ := by dsimp [c₃]; field_simp [hδ.ne']; ring
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  have hc₃ : 0 ≤ c₃ := by dsimp [c₃]; positivity
  exact ⟨hFirst.trans (div_le_div_of_nonneg_right (by linarith) hδ.le),
    hSecond.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)),
    hThird.trans (div_le_div_of_nonneg_right (by linarith) (pow_nonneg hδ.le _))⟩

end
end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
