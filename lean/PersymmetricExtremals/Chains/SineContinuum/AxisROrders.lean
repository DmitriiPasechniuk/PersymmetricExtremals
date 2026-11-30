import PersymmetricExtremals.Chains.SineContinuum.AxisWEndpointOrders

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

/-- The third derivative of `R` in terms of `Ξ₀`, `R'` and `R`. -/
theorem axisR_third_deriv_eq (u : ℝ) :
    deriv (deriv (deriv axisR)) u =
      -axisXiZero u - deriv axisR u/sinh u^2 + cosh u*axisR u/sinh u^3 := by
  unfold axisXiZero axisThirdOrder
  ring

/-- The orders of `R, R', R'', R'''` at the origin, with `L = log u⁻¹`. -/
theorem axisR_small_orders : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Ioo 0 δ,
    |axisR u| ≤ C*u^2*log u⁻¹^2 ∧
    |deriv axisR u| ≤ C*u*log u⁻¹^2 ∧
    |deriv (deriv axisR) u| ≤ C*log u⁻¹^2 ∧
    |deriv (deriv (deriv axisR)) u| ≤ C*log u⁻¹^2/u := by
  set S := sinh axisUB
  have hS : 0 ≤ S := (sinh_pos_iff.mpr axisUB_pos).le
  set C := 324*(4000+1920+99*S+35)+21384+1296
  refine ⟨min (exp (-1)) axisUB, lt_min (exp_pos _) axisUB_pos, C, by positivity, fun u hu => ?_⟩
  have hu0 := hu.1
  have hue : u < exp (-1) := hu.2.trans_le (min_le_left _ _)
  have hb : u ≤ axisUB := hu.2.le.trans (min_le_right _ _)
  have hu1 : u < 1 := hue.trans (exp_lt_one_iff.mpr (by norm_num))
  set L := log u⁻¹
  have hL : 1 < L := by
    simp only [L]; rw [log_inv, lt_neg]; exact (log_lt_iff_lt_exp hu0).mpr hue
  have hlogu : -log u = L := by simp only [L, log_inv]
  obtain ⟨hl1, _, _, haS, _⟩ := axis_q_boundary_geometry hu0 hb
  obtain ⟨hK, hl⟩ := axisKernel_small_bound hu0 hb
  obtain ⟨hR0, hR1, hR2⟩ := axisR_q_boundary_estimates hu0 hb
  set l := axisEll u
  set a := axisAOne u
  have ha := (axisA_pos hu0).1
  have hl18 : l ≤ 18*L := by linarith only [hl, hlogu, hL]
  have hl0 : 0 ≤ l := by linarith only [hl1]
  have hl2 : l^2 ≤ 324*L^2 := by nlinarith [hl18, hl0]
  set s := sinh u
  have hs : 0 < s := sinh_pos_iff.mpr hu0
  have hsu : u ≤ s := Real.self_le_sinh_iff.mpr hu0.le
  have hs2 : s ≤ 2*u := axis_sinh_le_two_mul hu0 hu1.le
  have ha2 : a ≤ 2*u := haS.trans hs2
  have hL2 : 0 ≤ L^2 := sq_nonneg L
  have hcosh : cosh u ≤ 2 := by
    have h := cosh_le_cosh.mpr (show |u| ≤ |(1:ℝ)| by
      rw [abs_of_pos hu0, abs_one]; exact hu1.le)
    have he := Real.exp_one_lt_d9
    have hn : exp (-1:ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    rw [cosh_eq (1:ℝ)] at h
    linarith only [h, he, hn]
  have hCa : 1296 ≤ C ∧ 21384 ≤ C ∧ 324*4000 ≤ C ∧ 324*(1920+99*S+35) ≤ C := by
    simp only [C]; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc |axisR u| ≤ a^2*l^2 := hR0
      _ ≤ (2*u)^2*(324*L^2) := mul_le_mul (pow_le_pow_left₀ ha.le ha2 2) hl2 (sq_nonneg _)
          (by positivity)
      _ = 1296*u^2*L^2 := by ring
      _ ≤ C*u^2*L^2 := by gcongr; exact hCa.1
  · calc |deriv axisR u| ≤ 33*a*l^2 := hR1
      _ ≤ 33*(2*u)*(324*L^2) := by gcongr
      _ = 21384*u*L^2 := by ring
      _ ≤ C*u*L^2 := by gcongr; exact hCa.2.1
  · calc |deriv (deriv axisR) u| ≤ 4000*l^2 := hR2
      _ ≤ 4000*(324*L^2) := by gcongr
      _ = (324*4000)*L^2 := by ring
      _ ≤ C*L^2 := by gcongr; exact hCa.2.2.1
  · rw [axisR_third_deriv_eq]
    have hT1 : |axisXiZero u| ≤ l^2*(1920/u+99*S) := by
      have := abs_nonneg (deriv axisR u); linarith only [hK, this]
    have hT2 : |deriv axisR u/s^2| ≤ 33*l^2/u := by
      rw [abs_div, abs_of_pos (pow_pos hs 2)]
      calc |deriv axisR u|/s^2 ≤ 33*a*l^2/s^2 := by gcongr
        _ ≤ 33*s*l^2/s^2 := by gcongr
        _ = 33*l^2/s := by field_simp
        _ ≤ 33*l^2/u := by gcongr
    have hT3 : |cosh u*axisR u/s^3| ≤ 2*l^2/u := by
      rw [abs_div, abs_mul, abs_of_pos (cosh_pos u), abs_of_pos (pow_pos hs 3)]
      calc cosh u*|axisR u|/s^3 ≤ 2*(a^2*l^2)/s^3 := by gcongr
        _ ≤ 2*(s^2*l^2)/s^3 := by gcongr
        _ = 2*l^2/s := by field_simp
        _ ≤ 2*l^2/u := by gcongr
    have hT1' : l^2*(1920/u+99*S) ≤ l^2*(1920+99*S)/u := by
      have : 99*S ≤ 99*S/u := le_div_self (by positivity) hu0 hu1.le
      rw [mul_div_assoc, add_div]
      exact mul_le_mul_of_nonneg_left (by linarith only [this]) (sq_nonneg l)
    calc |-axisXiZero u - deriv axisR u/s^2 + cosh u*axisR u/s^3|
        ≤ |axisXiZero u| + |deriv axisR u/s^2| + |cosh u*axisR u/s^3| := by
          refine (abs_add_le _ _).trans ?_
          have := abs_sub (-axisXiZero u) (deriv axisR u/s^2)
          rw [abs_neg] at this
          linarith only [this]
      _ ≤ l^2*(1920+99*S)/u + 33*l^2/u + 2*l^2/u := by linarith only [hT1, hT1', hT2, hT3]
      _ = l^2*(1920+99*S+35)/u := by ring
      _ ≤ (324*L^2)*(1920+99*S+35)/u := by gcongr
      _ = 324*(1920+99*S+35)*L^2/u := by ring
      _ ≤ C*L^2/u := by gcongr; exact hCa.2.2.2

/-- Growth of `R, R', R'', R'''` at most like `u^4` at infinity. -/
theorem axisR_large_orders : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
    |axisR u| ≤ C*(1+u)^4 ∧ |deriv axisR u| ≤ C*(1+u)^4 ∧
    |deriv (deriv axisR) u| ≤ C*(1+u)^4 ∧ |deriv (deriv (deriv axisR)) u| ≤ C*(1+u)^4 := by
  set S := sinh axisUB
  have hS : 0 ≤ S := (sinh_pos_iff.mpr axisUB_pos).le
  set K := 256*(4000+1920+200*S+3*S^2)
  set C := 625*536+K
  refine ⟨C, by positivity, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith only [hu]
  have hs1 : 1 ≤ sinh u := axis_one_le_sinh_one.trans (sinh_le_sinh.mpr hu)
  have hp : 1 ≤ (1+u)^4 := one_le_pow₀ (by linarith only [hu])
  have hcs : cosh u ≤ 2*sinh u := by
    have := cosh_sub_sinh u
    have he : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hu])
    linarith only [this, he, hs1]
  have hs0 : 0 < sinh u := sinh_pos_iff.mpr hu0
  have hs3 : sinh u ≤ sinh u^3 := by
    have h1 : 0 ≤ sinh u^2-1 := by nlinarith [hs1]
    nlinarith [mul_nonneg hs0.le h1]
  -- the third derivative through Ξ₀
  have hThird : |deriv (deriv (deriv axisR)) u| ≤
      (|axisXiZero u|+|deriv axisR u|)+|deriv axisR u|+2*|axisR u| := by
    rw [axisR_third_deriv_eq]
    have hT2 : |deriv axisR u/sinh u^2| ≤ |deriv axisR u| := by
      rw [abs_div, abs_of_pos (pow_pos hs0 2)]
      exact div_le_self (abs_nonneg _) (one_le_pow₀ hs1)
    have hT3 : |cosh u*axisR u/sinh u^3| ≤ 2*|axisR u| := by
      rw [abs_div, abs_mul, abs_of_pos (cosh_pos u), abs_of_pos (pow_pos hs0 3)]
      rw [div_le_iff₀ (pow_pos hs0 3)]
      calc cosh u*|axisR u| ≤ (2*sinh u)*|axisR u| := by gcongr
        _ ≤ 2*|axisR u| * sinh u^3 := by nlinarith [abs_nonneg (axisR u), hs3]
    calc _ ≤ |axisXiZero u| + |deriv axisR u/sinh u^2| + |cosh u*axisR u/sinh u^3| := by
          refine (abs_add_le _ _).trans ?_
          have := abs_sub (-axisXiZero u) (deriv axisR u/sinh u^2)
          rw [abs_neg] at this
          linarith only [this]
      _ ≤ _ := by linarith only [hT2, hT3, abs_nonneg (deriv axisR u)]
  rcases le_total axisUB u with hb | hb
  · obtain ⟨hR0, hR1, hR2⟩ := axisR_rho_boundary_estimates hu0 hb
    obtain ⟨hK, ht0, ht⟩ := axisKernel_large_bound hu0 hb
    set t := axisTailT u
    have ht4 : t^4 ≤ 625*(1+u)^4 := by
      have := pow_le_pow_left₀ ht0 (show t ≤ 5*(1+u) by linarith only [ht, hu]) 4
      nlinarith [this]
    have hK' : 536*625 ≤ C := by simp only [C, K]; nlinarith
    have hc : ∀ k : ℝ, 0 ≤ k → k ≤ 536 → k*t^4 ≤ C*(1+u)^4 := by
      intro k hk0 hk
      calc k*t^4 ≤ 536*(625*(1+u)^4) := mul_le_mul hk ht4 (by positivity) (by norm_num)
        _ = (536*625)*(1+u)^4 := by ring
        _ ≤ C*(1+u)^4 := by gcongr
    refine ⟨(hR0.trans (hc 2 (by norm_num) (by norm_num))),
      (hR1.trans (hc 8 (by norm_num) (by norm_num))),
      (hR2.trans (hc 60 (by norm_num) (by norm_num))), ?_⟩
    refine hThird.trans ?_
    have : (|axisXiZero u|+|deriv axisR u|)+|deriv axisR u|+2*|axisR u| ≤ 536*t^4 := by
      linarith only [hK, hR1, hR0]
    exact this.trans (hc 536 (by norm_num) le_rfl)
  · obtain ⟨hl1, _, _, haS, _⟩ := axis_q_boundary_geometry hu0 hb
    obtain ⟨hK, hl⟩ := axisKernel_small_bound hu0 hb
    obtain ⟨hR0, hR1, hR2⟩ := axisR_q_boundary_estimates hu0 hb
    set l := axisEll u
    set a := axisAOne u
    have ha := (axisA_pos hu0).1
    have hlog : 0 ≤ log u := log_nonneg hu
    have hl16 : l ≤ 16 := by linarith only [hl, hlog]
    have hl2 : l^2 ≤ 256 := by nlinarith [hl16, hl1]
    have haS' : a ≤ S := haS.trans (sinh_le_sinh.mpr hb)
    have hR0' : |axisR u| ≤ S^2*256 := hR0.trans (mul_le_mul (pow_le_pow_left₀ ha.le haS' 2) hl2
      (sq_nonneg _) (sq_nonneg _))
    have hR1' : |deriv axisR u| ≤ 33*S*256 := hR1.trans (by gcongr)
    have hR2' : |deriv (deriv axisR) u| ≤ 4000*256 := hR2.trans (by gcongr)
    have hK' : |axisXiZero u|+|deriv axisR u| ≤ 256*(1920+99*S) := by
      refine hK.trans ?_
      have : 1920/u ≤ 1920 := div_le_self (by norm_num) hu
      exact mul_le_mul hl2 (by linarith only [this]) (by positivity) (by norm_num)
    have hKC : K ≤ C := by simp only [C]; linarith only
    have hc : ∀ x : ℝ, x ≤ K → x ≤ C*(1+u)^4 := fun x hx =>
      (hx.trans hKC).trans (le_mul_of_one_le_right (by positivity) hp)
    refine ⟨hc _ (hR0'.trans (by simp only [K]; nlinarith)),
      hc _ (hR1'.trans (by simp only [K]; nlinarith)),
      hc _ (hR2'.trans (by simp only [K]; nlinarith)), hc _ ?_⟩
    refine hThird.trans ?_
    simp only [K]
    nlinarith [hK', hR1', hR0']

end
end PersymmetricExtremals.Chains.SineContinuum
