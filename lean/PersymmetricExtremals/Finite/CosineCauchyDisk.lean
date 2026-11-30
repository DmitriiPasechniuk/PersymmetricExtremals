import PersymmetricExtremals.Finite.CosineEnvelopeDerivative

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set Metric
noncomputable section

/-- Explicit finite branch of the minimum in (A.14). -/
def cosineEnvelopeMajorant (m : ℕ) (γ : ℝ) (θ : ℂ) : ℝ :=
  if θ=0 then ((m:ℝ)+1)^γ else min (((m:ℝ)+1)^γ) (‖θ‖^(-γ))

/-- The printed Cauchy disc lies in the strip, and the envelope on it has the stated scale. -/
theorem cosine_envelope_cauchy_disk {γ : ℝ} (hγ : 0<γ) {n m : ℕ} (hm : m≤n)
    {θ₀ : ℝ} (hθ₀ : θ₀∈Icc (0:ℝ) (3*π/4)) {θ : ℂ}
    (hθ : θ∈closedBall (θ₀:ℂ) (1/((n:ℝ)+1))) :
    θ∈cosineEnvelopeStrip n ∧
      cosineEnvelopeMajorant m γ θ≤(3:ℝ)^γ*(θ₀+1/((n:ℝ)+1))^(-γ) := by
  let N := (n:ℝ)+1
  let M := (m:ℝ)+1
  let ρ := 1/N
  let c : ℂ := θ₀
  let q := θ₀+ρ
  have hN : 0<N := by dsimp only [N]; positivity
  have hM : 0<M := by dsimp only [M]; positivity
  have hρ : 0<ρ := div_pos zero_lt_one hN
  have hq : 0<q := add_pos_of_nonneg_of_pos hθ₀.1 hρ
  have hMN : M≤N := by dsimp only [M,N]; exact_mod_cast Nat.succ_le_succ hm
  have hNρ : N*ρ=1 := by dsimp only [ρ]; field_simp [hN.ne']
  have hdist : ‖θ-c‖≤ρ := by simpa only [mem_closedBall,dist_eq_norm] using hθ
  have hRe : |θ.re-θ₀|≤ρ := by
    have H := Complex.abs_re_le_norm (θ-c)
    rw [Complex.sub_re,show c.re=θ₀ from Complex.ofReal_re θ₀] at H
    exact H.trans hdist
  have hIm : |θ.im|≤ρ := by
    have H := Complex.abs_im_le_norm (θ-c)
    rw [Complex.sub_im,show c.im=0 from Complex.ofReal_im θ₀,sub_zero] at H
    exact H.trans hdist
  have hθStrip : θ∈cosineEnvelopeStrip n := by
    change |θ.re|≤3*π/4+2/N ∧ |θ.im|≤2/N
    have hρ₂ : ρ≤2/N := div_le_div_of_nonneg_right (by norm_num) hN.le
    refine ⟨?_,hIm.trans hρ₂⟩
    calc
      _ = |θ.re-θ₀+θ₀| := by rw [sub_add_cancel]
      _ ≤ |θ.re-θ₀|+|θ₀| := abs_add_le _ _
      _ ≤ ρ+θ₀ := by rw [abs_of_nonneg hθ₀.1]; exact add_le_add hRe le_rfl
      _ ≤ _ := by linarith only [hρ₂,hθ₀.2]
  refine ⟨hθStrip,?_⟩
  change (if θ=0 then M^γ else min (M^γ) (‖θ‖^(-γ)))≤(3:ℝ)^γ*q^(-γ)
  by_cases hc : θ₀≤2*ρ
  · have hClose : M*q≤3 := by
      have hq₀ : q≤3*ρ := by dsimp only [q]; linarith only [hc]
      calc
        _ ≤ N*(3*ρ) := mul_le_mul hMN hq₀ hq.le hN.le
        _ = 3*(N*ρ) := by ring
        _ = _ := by rw [hNρ,mul_one]
    have hPow : M^γ≤(3:ℝ)^γ*q^(-γ) := by
      rw [rpow_neg hq.le,← div_eq_mul_inv]
      apply (le_div_iff₀ (rpow_pos_of_pos hq _)).mpr
      rw [← mul_rpow hM.le hq.le]
      exact rpow_le_rpow (by positivity) hClose hγ.le
    split_ifs
    · exact hPow
    · exact (min_le_left _ _).trans hPow
  · have hFar : q/3≤‖θ‖ := by
      calc
        _ ≤ θ₀-ρ := by dsimp only [q]; linarith only [lt_of_not_ge hc]
        _ ≤ θ.re := by linarith only [(abs_le.mp hRe).1]
        _ ≤ _ := Complex.re_le_norm _
    have hNorm : 0<‖θ‖ := (div_pos hq (by norm_num)).trans_le hFar
    rw [ite_eq_right (norm_pos_iff.mp hNorm)]
    refine (min_le_right _ _).trans ?_
    rw [rpow_neg hNorm.le,rpow_neg hq.le,← div_eq_mul_inv,← one_div]
    apply (div_le_div_iff₀ (rpow_pos_of_pos hNorm _) (rpow_pos_of_pos hq _)).mpr
    rw [one_mul,← mul_rpow (by norm_num : (0:ℝ)≤3) hNorm.le]
    have H : q≤3*‖θ‖ := by linarith only [hFar]
    exact rpow_le_rpow hq.le H hγ.le

end
end PersymmetricExtremals.Finite.CosineModel
