import Mathlib.Analysis.Complex.HasPrimitives

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Metric Set Filter
open scoped Topology

noncomputable section

private def cuspDisk (n : ℕ) : Set ℂ :=
  ball ((((n:ℝ)+1):ℂ)*I) ((n:ℝ)+1)

private theorem cuspDisk_mem {n : ℕ} {z : ℂ} :
    z ∈ cuspDisk n ↔ z.re^2+(z.im-((n:ℝ)+1))^2 < ((n:ℝ)+1)^2 := by
  rw [cuspDisk, mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' (by positivity)]
  simp [Complex.mul_re, Complex.mul_im]

private theorem mem_cuspDisk_im_pos {n : ℕ} {z : ℂ} (hz : z ∈ cuspDisk n) :
    0 < z.im := by
  have h := cuspDisk_mem.mp hz
  have hR : 0 < (n:ℝ)+1 := by positivity
  by_contra! hZ
  have hA : (n:ℝ)+1 ≤ (n:ℝ)+1-z.im := by linarith
  have hsq := pow_le_pow_left₀ hR.le hA 2
  nlinarith [sq_nonneg z.re]

private theorem cuspDisk_mono {m n : ℕ} (h : m ≤ n) : cuspDisk m ⊆ cuspDisk n := by
  intro z hz
  have hM := cuspDisk_mem.mp hz
  have hZ := mem_cuspDisk_im_pos hz
  have h' : (m:ℝ) ≤ n := by exact_mod_cast h
  have hprod : 0 ≤ z.im*((n:ℝ)-(m:ℝ)) := mul_nonneg hZ.le (sub_nonneg.mpr h')
  apply cuspDisk_mem.mpr
  nlinarith

private theorem I_mem_cuspDisk (n : ℕ) : I ∈ cuspDisk n := by
  apply cuspDisk_mem.mpr
  rw [Complex.I_re, Complex.I_im]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem exists_mem_cuspDisk {z : ℂ} (hz : 0 < z.im) : ∃ n : ℕ, z ∈ cuspDisk n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((z.re^2+z.im^2)/(2*z.im))
  have hp := (div_lt_iff₀ (by positivity : 0 < 2*z.im)).mp hn
  exact ⟨n, cuspDisk_mem.mpr (by nlinarith)⟩

/-- A holomorphic function on the upper half-plane has a primitive. The
primitive is obtained by gluing normalized primitives on an exhaustion by
internally tangent disks. -/
theorem cuspHalfPlane_isExact {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z) :
    Complex.IsExactOn f {z : ℂ | 0 < z.im} := by
  classical
  have hlocal (n : ℕ) : ∃ G : ℂ → ℂ, G I = 0 ∧
      ∀ z ∈ cuspDisk n, HasDerivAt G (f z) z := by
    have hd : DifferentiableOn ℂ f (cuspDisk n) :=
      fun z hz => (hf z (mem_cuspDisk_im_pos hz)).differentiableWithinAt
    exact (hd.isExactOn_ball).with_val_at I 0
  choose G hGI hG using hlocal
  have heq {m n : ℕ} (h : m ≤ n) : Set.EqOn (G m) (G n) (cuspDisk m) := by
    have hg₁ : DifferentiableOn ℂ (G m) (cuspDisk m) :=
      fun z hz => (hG m z hz).differentiableAt.differentiableWithinAt
    have hg₂ : DifferentiableOn ℂ (G n) (cuspDisk m) :=
      fun z hz => (hG n z (cuspDisk_mono h hz)).differentiableAt.differentiableWithinAt
    have hc : Convex ℝ (cuspDisk m) := convex_ball _ _
    exact Metric.isOpen_ball.eqOn_of_deriv_eq hc.isPreconnected hg₁ hg₂
      (fun z hz => (hG m z hz).deriv.trans (hG n z (cuspDisk_mono h hz)).deriv.symm)
      (I_mem_cuspDisk m) ((hGI m).trans (hGI n).symm)
  let j (z : ℂ) : ℕ := if h : 0 < z.im then (exists_mem_cuspDisk h).choose else 0
  let P (z : ℂ) := G (j z) z
  have hj (z : ℂ) (hz : 0 < z.im) : z ∈ cuspDisk (j z) := by
    dsimp [j]
    simp only [dite_eq_left hz]
    exact (exists_mem_cuspDisk hz).choose_spec
  have hagree (n : ℕ) : Set.EqOn P (G n) (cuspDisk n) := by
    intro z hz
    have hz' := hj z (mem_cuspDisk_im_pos hz)
    rcases le_total (j z) n with hn | hn
    · exact heq hn hz'
    · exact (heq hn hz).symm
  refine ⟨P, fun z hz => ?_⟩
  have hz' := hj z hz
  apply (hG _ z hz').congr_of_eventuallyEq
  have hN : cuspDisk (j z) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz'
  filter_upwards [hN] with w hw
  exact hagree _ hw
theorem cuspHalfPlane_open : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

theorem cuspHalfPlane_convex : Convex ℝ {z : ℂ | 0 < z.im} := by
  intro z hz w hw a b ha hb hab
  change 0 < z.im at hz
  change 0 < w.im at hw
  change 0 < (a • z + b • w).im
  rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
  rcases ha.eq_or_lt with h | h
  · have hb₁ : 0 < b := by linarith
    simp only [← h, zero_mul, zero_add]
    exact mul_pos hb₁ hw
  · exact add_pos_of_pos_of_nonneg (mul_pos h hz) (mul_nonneg hb hw.le)


end
end PersymmetricExtremals.Chains.SineContinuum
