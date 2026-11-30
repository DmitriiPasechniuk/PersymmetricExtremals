import PersymmetricExtremals.Finite.CosineLegendreProfileSums
import PersymmetricExtremals.Finite.CosineLegendreLogComparison

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set PersymmetricExtremals.Chains.SineContinuum.LegendreForm
noncomputable section

/-- Bounded distance from an endpoint retains the reciprocal logarithm
  from the Green diagonal in the comparison-chain estimate. -/
theorem legendreRelativeError_endpoint_bound {β : ℝ} (hβ : -1<β) (d : ℕ) :
    ∃ C>0, ∀ n : ℕ, 0<n → ∀ i : Fin (n+1), (i.val≤d ∨ i.rev.val≤d) →
      |legendreRelativeError hβ n i|≤C/(1+log ((n:ℝ)+1)) := by
  obtain ⟨A,hA,hBound⟩ := legendreRelativeError_half_log_bound hβ
  let L := 1+2*((d:ℝ)+legendreShift β)
  have hV := legendreShift_pos hβ
  have hd : 0≤(d:ℝ) := Nat.cast_nonneg _
  have hL : 1≤L := by dsimp only [L]; linarith only [hd,hV]
  have hL₀ := zero_lt_one.trans_le hL
  have hlog := log_nonneg hL
  refine ⟨A*(2+log L),by positivity,?_⟩
  have hHalf (n : ℕ) (hn : 0<n) (i : Fin (n+1)) (hi : i.val≤d)
      (ht : legendreNode β n i≤π/2) :
      |legendreRelativeError hβ n i|≤A*(2+log L)/(1+log ((n:ℝ)+1)) := by
    let k := (n:ℝ)+1
    let t := legendreNode β n i
    let ℓ := legendreLog t
    have hk₁ : 1≤k := by dsimp only [k]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have hk := zero_lt_one.trans_le hk₁
    have ht₀ : 0<t := (legendreNode_mem hβ i).1
    have hℓ : 1≤ℓ := legendreLog_ge_one ht₀ (legendreNode_mem hβ i).2.le
    have hℓ₀ := zero_lt_one.trans_le hℓ
    have hC : k*t≤π*L := by
      have hStep : k*legendreStep β n≤2*π := by
        simpa only [mul_comm k] using legendreStep_size_mul_le hβ n
      have hc : (i.val:ℝ)+legendreShift β≤(d:ℝ)+legendreShift β := by
        have hi' : (i.val:ℝ)≤d := by exact_mod_cast hi
        linarith only [hi']
      have h := mul_le_mul_of_nonneg hStep hc (mul_pos hk (legendreStep_pos hβ n)).le (by linarith only [hd,hV])
      unfold t legendreNode
      dsimp only [L]
      nlinarith only [h,pi_pos]
    have hA' : k≤L*(π/t) := by
      rw [← mul_div_assoc,mul_comm L π]
      exact (le_div_iff₀ ht₀).2 hC
    have hB := log_le_log hk hA'
    rw [log_mul hL₀.ne' (div_pos pi_pos ht₀).ne'] at hB
    have hAux : 1+log k≤(1+log L)*ℓ := by
      unfold ℓ legendreLog at *
      nlinarith only [hB,mul_nonneg hlog (sub_nonneg.mpr hℓ)]
    have hLog : 0≤log k := log_nonneg hk₁
    have hLogK : log k≤k-1 := log_le_sub_one_of_pos hk
    have hDen : 0<1+log k := by positivity
    have hLogFrac : log k/k^2≤1/(1+log k) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hk) hDen]
      have h1 := mul_le_mul_of_nonneg_right hLogK hDen.le
      have h2 := mul_le_mul_of_nonneg_left
        (show 1+log k≤k by linarith only [hLogK]) (sub_nonneg.mpr hk₁)
      nlinarith only [h1,h2,hk.le]
    have hI : (1:ℝ)≤(i.val:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) i.val]
    have hI₂ : 1≤((i.val:ℝ)+1)^2 := one_le_pow₀ hI
    have hEnd : 1/(((i.val:ℝ)+1)^2*ℓ)≤(1+log L)/(1+log k) := by
      calc
        _ ≤ 1/ℓ := one_div_le_one_div_of_le hℓ₀
          (le_mul_of_one_le_left hℓ₀.le hI₂)
        _ ≤ _ := by
          rw [div_le_div_iff₀ hℓ₀ hDen,one_mul]
          exact hAux
    have h := hBound n hn i ht
    change |legendreRelativeError hβ n i|≤A*(log k/k^2+1/(((i.val:ℝ)+1)^2*ℓ)) at h
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add hLogFrac hEnd) hA.le).trans_eq ?_)
    ring
  have hNear (n : ℕ) (i : Fin (n+1)) (ht : legendreNode β n i≤π/2) :
      i.val ≤ i.rev.val := by
    by_contra! hd'
    have h := (legendreNode_lt_iff hβ i.rev i).2 hd'
    rw [legendreNode_rev hβ] at h
    linarith only [h,ht]
  intro n hn i hi
  by_cases h : legendreNode β n i≤π/2
  · exact hHalf n hn i (hi.elim id (fun hD => (hNear n i h).trans hD)) h
  · have hR : legendreNode β n i.rev≤π/2 := by
      rw [legendreNode_rev hβ]
      have h' := lt_of_not_ge h
      linarith only [h']
    have hD : i.rev.val≤d := by
      rcases hi with hi'|hi'
      · exact (by simpa only [Fin.rev_rev] using hNear n i.rev hR : i.rev.val ≤ i.val).trans hi'
      · exact hi'
    rw [← legendreRelativeError_rev hβ i]
    exact hHalf n hn i.rev hD hR

end
end PersymmetricExtremals.Finite.CosineModel
