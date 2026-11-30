import PersymmetricExtremals.Chains.Continuum.ReferenceSpectrum

namespace PersymmetricExtremals.Chains.Continuum

open Real

/-- The linear lower bound for the three-halves power of the relative top level. -/
theorem packingThreeHalves_lower {x : ℝ} (hx : 0 ≤ x) :
    1-(3/2)*|x-1| ≤ x^(3/2:ℝ) := by
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,
    rpow_add' hx (by norm_num : (1+1/2:ℝ) ≠ 0), rpow_one, ← sqrt_eq_rpow]
  have hs := sq_sqrt hx
  have hp := mul_nonneg (sq_nonneg (sqrt x-1)) (show 0≤sqrt x+1/2 by positivity)
  have hl : 1+(3/2)*(x-1)≤x*sqrt x := by
    calc
      1+(3/2)*(x-1) ≤ 1+(3/2)*(x-1)+(sqrt x-1)^2*(sqrt x+1/2) := le_add_of_nonneg_right hp
      _ = x*sqrt x := by linear_combination (sqrt x-3/2)*hs
  linarith only [hl, neg_le_of_abs_le (le_refl |x-1|)]

/-- Absolute error in the ratio when the top level is bounded away from zero. -/
theorem packingNormalizedSqrt_error {r q : ℕ → ℝ} {ε : ℝ}
    (hr : 0<r 0) (hq : 0<q 0) (hε : ∀ k, |r k-q k|≤ε)
    (hmon : ∀ k, 0≤q k ∧ q k≤q 0) (k : ℕ) (s : ℝ) :
    r k/r 0-s=(r k-q k)/r 0+q k*((r 0)⁻¹-(q 0)⁻¹)+(q k/q 0-s) ∧
    |r k/r 0-s|≤2*ε/r 0+|q k/q 0-s| := by
  have he : r k/r 0-s=(r k-q k)/r 0+q k*((r 0)⁻¹-(q 0)⁻¹)+(q k/q 0-s) := by
    simp only [div_eq_mul_inv]
    ring
  refine ⟨he,?_⟩
  have hrec : |(r 0)⁻¹-(q 0)⁻¹|=|r 0-q 0|/(r 0*q 0) := by
    have h : (r 0)⁻¹-(q 0)⁻¹ = -(r 0-q 0)/(r 0*q 0) := by
      field_simp [hr.ne',hq.ne']
      ring
    rw [h,abs_div,abs_neg,abs_of_pos (mul_pos hr hq)]
  have hrec' : q k*|(r 0)⁻¹-(q 0)⁻¹|≤ε/r 0 := by
    rw [hrec]
    calc
      _ ≤ q 0*(|r 0-q 0|/(r 0*q 0)) :=
        mul_le_mul_of_nonneg_right (hmon k).2 (div_nonneg (abs_nonneg _) (mul_pos hr hq).le)
      _ = |r 0-q 0|/r 0 := by field_simp [hr.ne',hq.ne']
      _ ≤ ε/r 0 := div_le_div_of_nonneg_right (hε 0) hr.le
  have hfirst : |(r k-q k)/r 0|≤ε/r 0 := by
    rw [abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (hε k) hr.le
  rw [he]
  calc
    _ ≤ (|(r k-q k)/r 0|+|q k*((r 0)⁻¹-(q 0)⁻¹)|)+|q k/q 0-s| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2*ε/r 0+|q k/q 0-s| := by
      rw [abs_mul,abs_of_nonneg (hmon k).1]
      rw [show 2*ε/r 0=2*(ε/r 0) by ring]
      linarith only [hfirst,hrec']

/-- Relative errors at the top level and relative to the mass-scaled reference. -/
theorem packingRelativeTop_errors {μ γ T B ε c : ℝ} (hμ : 0≤μ) (hγ : 0<γ)
    (hT : 0<T) (hB : 0<B) (hε : ε≤B/2) (hc : c≤1/2)
    (hbase : B≤sqrt γ) (habs : |sqrt μ-sqrt γ|≤ε) (hrel : |γ/T-1|≤c) :
    B/2≤sqrt μ ∧ B^2/4≤μ ∧
      1/4≤μ/γ ∧ |μ/γ-1|≤3*ε/B ∧
      1/8≤μ/T ∧ |μ/T-1|≤c+5*ε/B := by
  have hq := sqrt_pos.2 hγ
  have ha := abs_le.1 habs
  have hr : B/2≤sqrt μ := by linarith only [ha.1,hε,hbase]
  have hμsq := sq_sqrt hμ
  have hγsq := sq_sqrt hγ.le
  have hr2 : B^2/4≤μ := by
    have H := pow_le_pow_left₀ (show 0≤B/2 by positivity) hr 2
    nlinarith only [H,hμsq]
  let z := sqrt μ/sqrt γ
  have he : z^2=μ/γ := by rw [div_pow,hμsq,hγsq]
  have hz₀ : 1/2≤z := (le_div_iff₀ hq).2 (by linarith only [ha.1,hε,hbase])
  have hz₁ : z≤3/2 := (div_le_iff₀ hq).2 (by linarith only [ha.2,hε,hbase])
  have hz : |z-1|≤ε/B := by
    have h₀ : 0≤ε := (abs_nonneg _).trans habs
    have hsame : z-1=(sqrt μ-sqrt γ)/sqrt γ := by
      unfold z
      rw [sub_div, div_self hq.ne']
    rw [hsame,abs_div,abs_of_pos hq]
    exact (div_le_div_of_nonneg_right habs hq.le).trans
      (div_le_div_of_nonneg_left h₀ hB hbase)
  have hrlo : 1/4≤μ/γ := by
    rw [← he]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hz₀ 2
    norm_num at h ⊢
    exact h
  have hrbound : |μ/γ-1|≤3*ε/B := by
    rw [← he,show z^2-1=(z-1)*(z+1) by ring,abs_mul,abs_of_nonneg (by linarith only [hz₀] : 0≤z+1)]
    have h := mul_le_mul hz (show z+1≤3 by linarith only [hz₁]) (by linarith only [hz₀])
      (div_nonneg ((abs_nonneg _).trans habs) hB.le)
    exact h.trans_eq (by ring)
  have htlo : 1/2≤γ/T := by linarith only [(abs_le.1 hrel).1,hc]
  have hthi : γ/T≤3/2 := by linarith only [(abs_le.1 hrel).2,hc]
  have hratio : (μ/γ)*(γ/T)=μ/T := by field_simp [hγ.ne',hT.ne']
  have hmlo : 1/8≤μ/T := by
    rw [← hratio]
    have h := mul_le_mul hrlo htlo (by norm_num : (0:ℝ)≤1/2)
      (div_nonneg hμ hγ.le)
    norm_num at h ⊢
    exact h
  have hmbound : |μ/T-1|≤c+5*ε/B := by
    rw [← hratio,show μ/γ*(γ/T)-1=(μ/γ-1)*(γ/T)+(γ/T-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (div_pos hγ hT)]
    have hp := mul_le_mul hrbound hthi (div_nonneg hγ.le hT.le)
      ((abs_nonneg _).trans hrbound)
    have heps := div_nonneg ((abs_nonneg _).trans habs) hB.le
    rw [show 3*ε/B*(3/2)=(9/2)*(ε/B) by ring] at hp
    rw [show 5*ε/B=5*(ε/B) by ring]
    linarith only [hp,hrel,heps]
  exact ⟨hr,hr2,hrlo,hrbound,hmlo,hmbound⟩

/-- The normalized trace defect follows from a relative eigenvalue error. -/
theorem packingReciprocal_error {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    |a⁻¹-b⁻¹|=b⁻¹*(a/b)⁻¹*|a/b-1| := by
  have he : a⁻¹-b⁻¹=-(b⁻¹*(a/b)⁻¹*(a/b-1)) := by
    rw [inv_div]
    field_simp [ha.ne',hb.ne']
    ring
  rw [he,abs_neg,abs_mul,abs_of_pos (mul_pos (inv_pos.mpr hb) (inv_pos.mpr (div_pos ha hb)))]

end PersymmetricExtremals.Chains.Continuum
