import PersymmetricExtremals.Finite.CosineGroundSineFactorEstimate
import PersymmetricExtremals.Finite.CosineGroundLinearFactorEstimate

namespace PersymmetricExtremals.Finite.CosineModel

open Real
noncomputable section

private theorem cosine_prefix_inverse_squares (m : ℕ) :
    (∑ j ∈ Finset.range m, 1/((j:ℝ)+1)^2) ≤ 2-2/((m:ℝ)+1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have hm : 0≤(m:ℝ) := by positivity
    have h₁ : 0<(m:ℝ)+1 := by positivity
    have h₂ : 0<(m:ℝ)+1+1 := by positivity
    have he : 1/((m:ℝ)+1)^2 ≤ 2/(((m:ℝ)+1)*((m:ℝ)+1+1)) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos h₁) (mul_pos h₁ h₂)).mpr
      nlinarith only [sq_nonneg (m:ℝ),hm]
    calc
      _ ≤ 2-2/((m:ℝ)+1)+2/(((m:ℝ)+1)*((m:ℝ)+1+1)) := add_le_add ih he
      _ = _ := by field_simp [h₁.ne',h₂.ne']; ring

private theorem cosine_prefix_steps (m : ℕ) :
    (∑ j ∈ Finset.range m, ((j:ℝ)+1))≤(m:ℝ)^2 := by
  calc
    _ ≤ ∑ _ ∈ Finset.range m, (m:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_two]

private theorem cosine_log_prefix (m : ℕ) :
    (∑ j ∈ Finset.range m, (log ((j:ℝ)+2)-log ((j:ℝ)+1)))=log ((m:ℝ)+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    have h : (m:ℝ)+1+1=(m:ℝ)+2 := by ring
    rw [h]
    ring

/-- The product of the sine factors has the printed power up to fixed positive constants. -/
theorem ground_sine_product_log_power {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) :
    ∃ A > (0:ℝ), ∃ n₀ : ℕ, ∀ n≥n₀, ∀ m : ℕ, m≤n → (m:ℝ)≤((n:ℝ)+1)/2+2 →
      |(∑ j ∈ Finset.range m, log (groundSineFactor n γ d j))-(2*γ-1)*log ((m:ℝ)+1)|≤A := by
  obtain ⟨B,hB,n₀,hSine⟩ := ground_sine_factor_log_error hγ hd
  obtain ⟨D,hD,hLinear⟩ := ground_linear_factor_log_quadratic hγ hd
  let A := B*π^2+2*D
  refine ⟨A,by dsimp only [A]; positivity,n₀,?_⟩
  intro n hn m hm hRange
  let h := step n γ d
  let k := 2*γ-1
  let e (j : ℕ) := log (groundSineFactor n γ d j)-k*(log ((j:ℝ)+2)-log ((j:ℝ)+1))
  have hh : 0<h := step_pos hγ hd
  have hz : 0≤(m:ℝ) := by positivity
  have hBound (j : ℕ) (hj : j∈Finset.range m) :
      |e j|≤B*((j:ℝ)+1)*h^2+D/((j:ℝ)+1)^2 := by
    have hJ : (j:ℝ)≤m := by exact_mod_cast (Finset.mem_range.mp hj).le
    dsimp only [e]
    rw [show log (groundSineFactor n γ d j)-k*(log ((j:ℝ)+2)-log ((j:ℝ)+1))=
      (log (groundSineFactor n γ d j)-log (groundLinearFactor γ d j))+
        (log (groundLinearFactor γ d j)-k*(log ((j:ℝ)+2)-log ((j:ℝ)+1))) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hSine n hn j (hJ.trans hRange)) (hLinear j))
  have hStep : (m:ℝ)*h≤π := by
    rw [← size_mul_step (n := n) hγ hd]
    apply mul_le_mul_of_nonneg_right _ hh.le
    have hMN : (m:ℝ)≤n := by exact_mod_cast hm
    unfold size
    linarith only [hMN,hγ,hd]
  have hSquare : (m:ℝ)^2*h^2≤π^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hz hh.le) hStep 2
  have hError : |∑ j ∈ Finset.range m, e j|≤A := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, |e j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m, (B*((j:ℝ)+1)*h^2+D/((j:ℝ)+1)^2) := Finset.sum_le_sum hBound
      _ = B*(∑ j ∈ Finset.range m, ((j:ℝ)+1))*h^2+
          D*(∑ j ∈ Finset.range m, 1/((j:ℝ)+1)^2) := by
        have h₁ : (∑ j ∈ Finset.range m, B*((j:ℝ)+1)*h^2)=
            B*(∑ j ∈ Finset.range m, ((j:ℝ)+1))*h^2 := by
          rw [Finset.mul_sum,Finset.sum_mul]
        have h₂ : (∑ j ∈ Finset.range m, D/((j:ℝ)+1)^2)=
            D*(∑ j ∈ Finset.range m, 1/((j:ℝ)+1)^2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [Finset.sum_add_distrib,h₁,h₂]
      _ ≤ B*(m:ℝ)^2*h^2+D*2 := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cosine_prefix_steps m) hB.le) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left ((cosine_prefix_inverse_squares m).trans (sub_le_self _ (by positivity))) hD.le)
      _ ≤ A := by
        change B*(m:ℝ)^2*h^2+D*2≤B*π^2+2*D
        rw [mul_assoc,mul_comm D]
        exact add_le_add (mul_le_mul_of_nonneg_left hSquare hB.le) le_rfl
  have hSum : (∑ j ∈ Finset.range m, e j)=
      (∑ j ∈ Finset.range m, log (groundSineFactor n γ d j))-k*log ((m:ℝ)+1) := by
    dsimp only [e]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,cosine_log_prefix]
  rw [hSum] at hError
  exact hError

end
end PersymmetricExtremals.Finite.CosineModel
