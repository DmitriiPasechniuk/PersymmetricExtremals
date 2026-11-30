import PersymmetricExtremals.Finite.CosineLegendreProfileWeights

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set Chains.SineContinuum
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem shiftedModel_energy_from_profile (hβ : -1 < β) (n : ℕ) :
    (shiftedModel hβ n).energy = (1-epsilon β n)⁻¹ ^ 2 *
      ((shiftedSize β (n+1))^2*(∑ m : Fin (n+1),
        (legendreProfile β n m)^2*(1+legendreRelativeError hβ n m)^2)) := by
  rw [shiftedModel_energy_eq]
  congr 1
  unfold Chains.Jacobi.energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [legendreRelativeError_equation hβ m]
  ring

private theorem shiftedSize_printed_bounds (hβ : -1 < β) (n : ℕ) :
    (3/4:ℝ) ≤ shiftedSize β (n+1) ∧
    shiftedSize β (n+1) ≤ (1+|(β+1/2)/2|)*((n:ℝ)+1) := by
  unfold shiftedSize
  push_cast
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  constructor
  · linarith only [hβ,hn]
  · have h := le_abs_self ((β+1/2)/2)
    have h' := mul_nonneg (abs_nonneg ((β+1/2)/2)) hn
    nlinarith only [h,h']

private theorem affine_prefactor_bounds (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ,
      let N := shiftedSize β (n+1)
      let e := epsilon β n
      (1-e)⁻¹ ^ 2 ≤ 2 ∧ |(1-e)⁻¹ ^ 2-1| ≤ C/N^2 := by
  let A := |1/4-β^2|/4
  let B := A/(3/4)^2
  let C := (2+B)*A/(3/4)^2+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n
  dsimp only
  let N := shiftedSize β (n+1)
  let e := epsilon β n
  have hN : (3/4:ℝ) ≤ N := (shiftedSize_printed_bounds hβ n).1
  have hN' : 0 < N := (by norm_num : (0:ℝ)<3/4).trans_le hN
  have hE : |e|=A/N^2 := by
    dsimp only [e,epsilon,A,N]
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ 4*shiftedSize β (n+1)^2)]
    ring
  have heB : |e| ≤ B := by
    rw [hE]
    exact div_le_div_of_nonneg_left hA (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hN 2)
  have he : e ≤ 1/4 := by
    unfold e epsilon
    have hDen : 1 ≤ 4*N^2 := by
      have hN₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) hN 2
      nlinarith only [hN₂]
    apply (div_le_iff₀ (show 0 < 4*N^2 by positivity)).mpr
    nlinarith only [hDen,sq_nonneg β]
  have hgap : (3/4:ℝ) ≤ 1-e := by linarith only [he]
  have hpos : 0 < 1-e := (by norm_num : (0:ℝ)<3/4).trans_le hgap
  have hgap₂ : (3/4:ℝ)^2 ≤ (1-e)^2 := pow_le_pow_left₀ (by norm_num) hgap 2
  constructor
  · have hInv := one_div_le_one_div_of_le (show (0:ℝ)<(3/4)^2 by norm_num) hgap₂
    have hh : (1-e)⁻¹ ^ 2 ≤ ((3/4:ℝ)^2)⁻¹ := by simpa only [one_div,inv_pow] using hInv
    exact hh.trans (by norm_num)
  have heq : (1-e)⁻¹ ^ 2-1=(2-e)*e/(1-e)^2 := by
    field_simp [hpos.ne']
    ring
  rw [heq,abs_div,abs_of_pos (sq_pos_of_pos hpos),abs_mul]
  have hM : |2-e| ≤ 2+B := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact add_le_add le_rfl heB
  have hc := mul_le_mul_of_nonneg_right hM (abs_nonneg e)
  calc
    _ ≤ (2+B)*|e|/(1-e)^2 := div_le_div_of_nonneg_right hc (sq_nonneg _)
    _ ≤ (2+B)*|e|/(3/4)^2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hgap₂
    _ = ((2+B)*A/(3/4)^2)/N^2 := by rw [hE]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      dsimp only [C]
      linarith

theorem legendreProfile_adjusted_sum_bound (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n →
      |(∑ m : Fin (n+1), (legendreProfile β n m)^2*(1+legendreRelativeError hβ n m)^2) -
        shiftedSize β (n+1)*cSin| ≤
        C*log ((n:ℝ)+1)/((n:ℝ)+1) := by
  obtain ⟨A,hA,hA'⟩ := legendreProfile_sample_square_sum hβ
  obtain ⟨B,hB,hB'⟩ := legendreProfile_weighted_error_sum hβ
  obtain ⟨D,hD,hD'⟩ := legendreRelativeError_uniform_bound hβ
  let C := (2+D)*B+(A*2*π)/log 2
  have hlog₂ := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n hn
  let h := legendreStep β n
  let N := (n:ℝ)+1
  let p (m : Fin (n+1)) := (legendreProfile β n m)^2
  let e := legendreRelativeError hβ n
  have hN : 0 < N := by dsimp [N]; positivity
  have hlog : log 2 ≤ log N := log_le_log (by norm_num) (by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [N]
    linarith only [hn'])
  have hstep : h ≤ 2*π/N := (le_div_iff₀ hN).mpr (legendreStep_size_mul_le hβ n)
  have hstep' : A*h ≤ (((A*2*π)/log 2)*log N)/N := by
    calc
      _ ≤ A*(2*π/N) := mul_le_mul_of_nonneg_left hstep hA.le
      _ = (A*2*π/N)*1 := by ring
      _ ≤ (A*2*π/N)*(log N/log 2) :=
        mul_le_mul_of_nonneg_left ((one_le_div hlog₂).mpr hlog) (by positivity)
      _ = _ := by ring
  have hpoint (m : Fin (n+1)) : |p m*(1+e m)^2-p m| ≤ (2+D)*(p m*|e m|) := by
    have he : p m*(1+e m)^2-p m = p m*(e m*(2+e m)) := by ring
    rw [he,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ p m from sq_nonneg _)]
    have hm : |2+e m| ≤ 2+D := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact add_le_add le_rfl (hD' n m)
    calc
      _ ≤ p m*(|e m| *(2+D)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  have hsum : |(∑ m : Fin (n+1), p m*(1+e m)^2)-(∑ m : Fin (n+1), p m)| ≤
      (2+D)*(B*log N/N) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ m : Fin (n+1), |p m*(1+e m)^2-p m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin (n+1), (2+D)*(p m*|e m|) := Finset.sum_le_sum (fun m _ => hpoint m)
      _ = (2+D)*(∑ m : Fin (n+1), p m*|e m|) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB' n hn) (by positivity)
  let S := ∑ m : Fin (n+1), p m*(1+e m)^2
  let T := ∑ m : Fin (n+1), p m
  let P := shiftedSize β (n+1)*cSin
  change |S-P| ≤ C*log N/N
  rw [show S-P=(S-T)+(T-P) by ring]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ (2+D)*(B*log N/N)+A*h := add_le_add hsum (hA' n hn)
    _ ≤ (2+D)*(B*log N/N)+(((A*2*π)/log 2)*log N)/N := add_le_add le_rfl hstep'
    _ = _ := by dsimp only [C]; ring

theorem shiftedModel_energy_comparison (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n →
      |(shiftedModel hβ n).energy-cSin*(shiftedSize β (n+1))^3| ≤
        C*((n:ℝ)+1)*log ((n:ℝ)+1) := by
  obtain ⟨A,hA,hA'⟩ := legendreProfile_adjusted_sum_bound hβ
  obtain ⟨B,hB,hB'⟩ := affine_prefactor_bounds hβ
  let M := 1+|(β+1/2)/2|
  let C := 2*A*M^2+B*|cSin| *M/log 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hlog₂ := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n hn
  let N := shiftedSize β (n+1)
  let k := (n:ℝ)+1
  let e := epsilon β n
  let q := (1-e)⁻¹ ^ 2
  let S := ∑ m : Fin (n+1), (legendreProfile β n m)^2*(1+legendreRelativeError hβ n m)^2
  have hk : 0 < k := by dsimp [k]; positivity
  have hN := (shiftedSize_printed_bounds hβ n).1
  have hNpos : 0 < N := (by norm_num : (0:ℝ)<3/4).trans_le hN
  have hNM : N ≤ M*k := (shiftedSize_printed_bounds hβ n).2
  have hlog : log 2 ≤ log k := log_le_log (by norm_num) (by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [k]
    linarith only [hn'])
  have hlog₀ : 0 ≤ log k := hlog₂.le.trans hlog
  obtain ⟨hq,hq'⟩ := hB' n
  have h₁ : |q*N^2*(S-N*cSin)| ≤ 2*A*M^2*k*log k := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ q*N^2 by dsimp [q]; positivity)]
    have hNT := pow_le_pow_left₀ hNpos.le hNM 2
    have hQ : q*N^2 ≤ 2*(M*k)^2 := mul_le_mul hq hNT (sq_nonneg _) (by norm_num)
    calc
      _ ≤ (2*(M*k)^2)*(A*log k/k) := mul_le_mul hQ (hA' n hn) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp [hk.ne']
  have h₂ : |(q-1)*(cSin*N^3)| ≤ (B*|cSin| *M/log 2)*k*log k := by
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos hNpos _)]
    calc
      _ ≤ (B/N^2)*(|cSin| *N^3) := mul_le_mul_of_nonneg_right hq' (by positivity)
      _ = B*|cSin| *N := by field_simp [hNpos.ne']
      _ ≤ (B*|cSin|)*(M*k) := mul_le_mul_of_nonneg_left hNM (by positivity)
      _ = ((B*|cSin|)*(M*k))*1 := by ring
      _ ≤ ((B*|cSin|)*(M*k))*(log k/log 2) :=
        mul_le_mul_of_nonneg_left ((one_le_div hlog₂).mpr hlog) (by positivity)
      _ = _ := by ring
  rw [shiftedModel_energy_from_profile hβ n]
  change |q*(N^2*S)-cSin*N^3| ≤ C*k*log k
  rw [show q*(N^2*S)-cSin*N^3 = q*N^2*(S-N*cSin)+(q-1)*(cSin*N^3) by ring]
  calc
    _ ≤ |q*N^2*(S-N*cSin)|+|(q-1)*(cSin*N^3)| := abs_add_le _ _
    _ ≤ 2*A*M^2*k*log k+(B*|cSin| *M/log 2)*k*log k := add_le_add h₁ h₂
    _ = _ := by dsimp only [C]; ring

end
end PersymmetricExtremals.Finite.CosineModel
