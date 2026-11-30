import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelNormalTheorems

/-! The factorization of the spatial weights in Lemma 6.5. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Filter Real Set
open scoped Topology

def profileXiEta (n : ℕ) : ℝ :=
  1+1/(8*profileFrequency n^2*(2*profileFrequency n^2-1))

private theorem profileFrequency_half_le (n : ℕ) : (1/2:ℝ) ≤ profileFrequency n := by
  unfold profileFrequency
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem profileFrequency_excess_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < 2*profileFrequency n^2-1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hν : (3/2:ℝ) ≤ profileFrequency n := by unfold profileFrequency; linarith
  have hs := pow_le_pow_left₀ (show 0 ≤ (3/2:ℝ) by norm_num) hν 2
  nlinarith only [hs]

theorem profileKappa_eta_factor (n : ℕ) :
    profileKappa n = profileXiEta n*(1-1/(2*profileFrequency n^2)) := by
  by_cases hn : n = 0
  · subst n
    norm_num [profileXiEta,profileKappa,profileFrequency]
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hν : 0 < profileFrequency n := (by norm_num : (0:ℝ) < 1/2).trans_le (profileFrequency_half_le n)
  let a := profileFrequency n^2
  have ha : a ≠ 0 := pow_ne_zero 2 hν.ne'
  have hExcess : 2*a-1 ≠ 0 := (profileFrequency_excess_pos hn').ne'
  have hLinear : 1-1/(2*a) = (2*a-1)/(2*a) := by field_simp [ha]
  have hCancel : (1/(8*a*(2*a-1)))*((2*a-1)/(2*a)) = 1/(16*a^2) := by
    rw [div_mul_div_comm]
    have hDen : 8*a*(2*a-1)*(2*a) = (2*a-1)*(16*a^2) := by ring
    rw [hDen,one_mul,← mul_div_mul_left 1 (16*a^2) hExcess,mul_one]
  change (1-1/(4*a))^2 = (1+1/(8*a*(2*a-1)))*(1-1/(2*a))
  calc
    _ = (1-1/(2*a))+1/(16*a^2) := by field_simp [ha]; ring
    _ = _ := by rw [← hCancel,← hLinear]; ring

theorem profileXiEta_pos {n : ℕ} (hn : 1 ≤ n) : 0 < profileXiEta n := by
  have h := profileFrequency_excess_pos hn
  have hν : 0 < profileFrequency n := (by norm_num : (0:ℝ) < 1/2).trans_le (profileFrequency_half_le n)
  unfold profileXiEta
  positivity

theorem profileXiEta_strictAnti : StrictAntiOn profileXiEta (Ici 1) := by
  intro n hn m hm hnm
  have hν : profileFrequency n < profileFrequency m := by
    unfold profileFrequency
    have hcast : (n:ℝ) < m := by exact_mod_cast hnm
    linarith only [hcast]
  have hn₀ : 0 ≤ profileFrequency n := (by norm_num : (0:ℝ) ≤ 1/2).trans (profileFrequency_half_le n)
  have hs := pow_lt_pow_left₀ hν hn₀ (by decide : 2 ≠ 0)
  have hDiff : 2*profileFrequency n^2-1 < 2*profileFrequency m^2-1 := by linarith
  have hν₀ : 0 < profileFrequency m := (by norm_num : (0:ℝ) < 1/2).trans_le (profileFrequency_half_le m)
  have hDen : 8*profileFrequency n^2*(2*profileFrequency n^2-1) <
      8*profileFrequency m^2*(2*profileFrequency m^2-1) := by
    apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    · exact mul_le_mul_of_nonneg_left hs.le (by norm_num)
    · exact hDiff
    · exact (profileFrequency_excess_pos hn).le
    · positivity
  have hDen₀ : 0 < 8*profileFrequency n^2*(2*profileFrequency n^2-1) := by
    have hν₀' : 0 < profileFrequency n := (by norm_num : (0:ℝ) < 1/2).trans_le (profileFrequency_half_le n)
    have := profileFrequency_excess_pos hn
    positivity
  unfold profileXiEta
  have hLt := div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 1) hDen₀ hDen
  linarith only [hLt]

theorem profileXiTilde_tendsto_zero : Tendsto profileXiTilde atTop (𝓝 0) := by
  have hBound (n : ℕ) : ‖profileXiTilde n‖ ≤ ‖profileXi n‖ := by
    have hν := profileFrequency_half_le n
    have hn : 0 < profileFrequency n := (by norm_num : (0:ℝ) < 1/2).trans_le hν
    have hs := pow_le_pow_left₀ (show 0 ≤ (1/2:ℝ) by norm_num) hν 2
    have hPos : 0 < 2*profileFrequency n^2 := by positivity
    have hlo : 0 ≤ 1/(2*profileFrequency n^2) := by positivity
    have hhi : 1/(2*profileFrequency n^2) ≤ 2 := (div_le_iff₀ hPos).2 (by nlinarith only [hs])
    have hA : |1-1/(2*profileFrequency n^2)| ≤ 1 := abs_le.mpr ⟨by linarith only [hhi],by linarith only [hlo]⟩
    rw [profileXiTilde,norm_mul,Real.norm_eq_abs (1-1/(2*profileFrequency n^2))]
    exact mul_le_of_le_one_left (norm_nonneg _) hA
  apply squeeze_zero_norm hBound
  simpa only [norm_zero] using spatialAbel_profileXi_tendsto_zero.norm

theorem profileXiTilde_neg_of_increasing (hinc : StrictMonoOn profileXiTilde (Ici 3))
    {n : ℕ} (hn : 3 ≤ n) : profileXiTilde n < 0 := by
  have hn' : n+1 ∈ Ici 3 := hn.trans (Nat.le_succ n)
  have hUpper : profileXiTilde (n+1) ≤ 0 := by
    apply ge_of_tendsto profileXiTilde_tendsto_zero
    exact (eventually_ge_atTop (n+1)).mono (fun m hm => hinc.monotoneOn hn' (hn'.trans hm) hm)
  exact (hinc hn hn' (Nat.lt_succ_self n)).trans_le hUpper

theorem profileKappaXi_succ_sub (n : ℕ) :
    profileKappa (n+1)*profileXi (n+1)-profileKappa n*profileXi n =
      profileXiEta (n+1)*(profileXiTilde (n+1)-profileXiTilde n)+
        (profileXiEta (n+1)-profileXiEta n)*profileXiTilde n := by
  rw [profileKappa_eta_factor (n+1),profileKappa_eta_factor n]
  unfold profileXiTilde
  ring

theorem profileKappaXi_succ_sub_pos (hinc : StrictMonoOn profileXiTilde (Ici 3))
    {n : ℕ} (hn : 3 ≤ n) :
    0 < profileKappa (n+1)*profileXi (n+1)-profileKappa n*profileXi n := by
  have hn₁ : 1 ≤ n := (by decide : 1 ≤ (3:ℕ)).trans hn
  have hSucc := Nat.lt_succ_self n
  rw [profileKappaXi_succ_sub]
  exact add_pos (mul_pos (profileXiEta_pos (hn₁.trans hSucc.le))
    (sub_pos.mpr (hinc hn (hn.trans hSucc.le) hSucc)))
    (mul_pos_of_neg_of_neg (sub_neg.mpr (profileXiEta_strictAnti hn₁ (hn₁.trans hSucc.le) hSucc))
      (profileXiTilde_neg_of_increasing hinc hn))

theorem profileOmega_succ_lt_of_xiTilde_increasing (hinc : StrictMonoOn profileXiTilde (Ici 3))
    {n : ℕ} (hn : 3 ≤ n) : profileOmega (n+1) < profileOmega n := by
  simp only [profileOmega,mul_assoc]
  exact mul_lt_mul_of_neg_left (sub_pos.mp (profileKappaXi_succ_sub_pos hinc hn))
    (neg_lt_zero.mpr (by positivity))

end

end PersymmetricExtremals.Chains.SineContinuum
