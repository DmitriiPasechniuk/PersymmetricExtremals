import PersymmetricExtremals.Chains.SineContinuum.LegendreGreenLogBounds
import PersymmetricExtremals.Finite.CosineLegendreDiagonalBounds

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum.LegendreForm
noncomputable section

theorem legendreLog_sq_le_sqrt {s : ℝ} (hs : 0 < s) (hs' : s ≤ π) :
    (legendreLog s)^2 ≤ 16*sqrt (π/s) := by
  let x := π/s
  let d := sqrt (sqrt x)
  have hx : 0 < x := div_pos pi_pos hs
  have hd : 0 < d := sqrt_pos_of_pos (sqrt_pos_of_pos hx)
  have hlog : 4*log d = log x := by
    dsimp only [d]
    rw [log_sqrt (sqrt_nonneg _),log_sqrt hx.le]
    ring
  have hbound : legendreLog s ≤ 4*d := by
    unfold legendreLog
    change 1+log x ≤ 4*d
    rw [← hlog]
    linarith only [log_le_sub_one_of_pos hd]
  rw [show 16*sqrt x = (4*d)^2 by
    have he : d^2=sqrt x := sq_sqrt (sqrt_nonneg x)
    nlinarith only [he]]
  exact pow_le_pow_left₀ (zero_le_one.trans (legendreLog_ge_one hs hs')) hbound 2

private theorem inverseSqrt_le_telescoping (k : ℕ) :
    1/sqrt ((k:ℝ)+1) ≤ 2*(sqrt ((k:ℝ)+1)-sqrt (k:ℝ)) := by
  let a := sqrt ((k:ℝ)+1)
  let b := sqrt (k:ℝ)
  have ha : 0 < a := sqrt_pos_of_pos (by positivity)
  have hb : b ≤ a := sqrt_le_sqrt (by linarith)
  have ha₂ : a^2=(k:ℝ)+1 := sq_sqrt (by positivity)
  have hb₂ : b^2=(k:ℝ) := sq_sqrt (by positivity)
  have hab : (a-b)*(a+b)=1 := by nlinarith only [ha₂,hb₂]
  refine (div_le_iff₀ ha).mpr ?_
  have h := mul_le_mul_of_nonneg_left (show a+b ≤ 2*a by linarith only [hb])
    (sub_nonneg.mpr hb)
  rw [hab] at h
  change 1 ≤ (2*(a-b))*a
  nlinarith only [h]

theorem legendre_profile_inverseSqrt_sum (n : ℕ) :
    (∑ k : Fin n, 1/sqrt ((k.val:ℝ)+1)) ≤ 2*sqrt (n:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => 1/sqrt ((k:ℝ)+1))]
  induction n with
  | zero => simp
  | succ n hn =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith only [hn,inverseSqrt_le_telescoping n]

theorem legendreStep_size_mul_le {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    legendreStep β n*((n:ℝ)+1) ≤ 2*π := by
  have hv : (3/8:ℝ) ≤ legendreShift β := by
    unfold legendreShift center betaRight
    linarith only [hβ]
  have he : (n:ℝ)+1 ≤ 2*((n:ℝ)+2*legendreShift β) := by
    linarith only [hv,Nat.cast_nonneg (α := ℝ) n]
  have h := mul_le_mul_of_nonneg_right he (legendreStep_pos hβ n).le
  nlinarith only [h,legendreStep_mul hβ n]

theorem legendreProfile_log_sum_le {β : ℝ} (hβ : -1 < β) (n : ℕ) (hn : 0 < n)
    (I : Finset (Fin (n+1))) :
    let h := legendreStep β n
    h*(∑ m ∈ I,
      (legendreLog (min ((m.val:ℝ)+1) ((n:ℝ)+1-(m.val:ℝ))*h))^2) ≤ 128*π := by
  dsimp only
  let h := legendreStep β n
  let d := sqrt (π/h)
  let N := (n:ℝ)+1
  let L (m : Fin (n+1)) := (m.val:ℝ)+1
  let R (m : Fin (n+1)) := N-(m.val:ℝ)
  let f (m : Fin (n+1)) := 1/sqrt (L m)+1/sqrt (R m)
  have hh : 0 < h := legendreStep_pos hβ n
  have hd : 0 < d := sqrt_pos_of_pos (div_pos pi_pos hh)
  have hN : 0 < N := by dsimp [N]; positivity
  have hgo (m : Fin (n+1)) (_ : m ∈ I) :
      (legendreLog (min (L m) (R m)*h))^2 ≤ (16*d)*f m := by
    have hm : (m.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    have hL : 0 < L m := by dsimp [L]; positivity
    have hR : 0 < R m := by dsimp [R,N]; linarith only [hm]
    have hr : 0 < min (L m) (R m) := lt_min hL hR
    have hₙ : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hV : (3/8:ℝ) ≤ legendreShift β := by
      unfold legendreShift center betaRight
      linarith only [hβ]
    have huv : min (L m) (R m) ≤ (n:ℝ)+2*legendreShift β := by
      have hsum : L m+R m=(n:ℝ)+2 := by dsimp [L,R,N]; ring
      linarith only [hsum,hₙ,hV,min_le_left (L m) (R m),min_le_right (L m) (R m)]
    have hu : min (L m) (R m)*h ≤ π :=
      (mul_le_mul_of_nonneg_right huv hh.le).trans_eq (legendreStep_mul hβ n)
    have H := legendreLog_sq_le_sqrt (mul_pos hr hh) hu
    refine H.trans ?_
    have he : π/(min (L m) (R m)*h)= (π/h)/min (L m) (R m) := by
      rw [div_div, mul_comm h]
    rw [he,sqrt_div (div_nonneg pi_pos.le hh.le)]
    change 16*(d/sqrt (min (L m) (R m))) ≤ (16*d)*f m
    have hcmp : 1/sqrt (min (L m) (R m)) ≤ f m := by
      rcases le_total (L m) (R m) with hl | hr'
      · rw [min_eq_left hl]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right hr']
        exact le_add_of_nonneg_left (by positivity)
    calc
      _ = (16*d)*(1/sqrt (min (L m) (R m))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcmp (by positivity)
  have hRsum : (∑ m : Fin (n+1), 1/sqrt (R m)) =
      ∑ m : Fin (n+1), 1/sqrt (L m) := by
    have he (m : Fin (n+1)) : R m=L m.rev := by
      have hm := Nat.le_of_lt_succ m.isLt
      dsimp [R,L,N]
      rw [show n+1-(m.val+1)=n-m.val by omega,Nat.cast_sub hm]
      ring
    simp_rw [he]
    exact Equiv.sum_comp Fin.revPerm (fun m : Fin (n+1) => 1/sqrt (L m))
  have hSum : (∑ m ∈ I, f m) ≤ 4*sqrt N := by
    calc
      _ ≤ ∑ m : Fin (n+1), f m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro m _ _
        dsimp only [f]
        positivity
      _ = (∑ m : Fin (n+1), 1/sqrt (L m))+(∑ m : Fin (n+1), 1/sqrt (R m)) :=
        Finset.sum_add_distrib
      _ ≤ 4*sqrt N := by
        rw [hRsum]
        have h := legendre_profile_inverseSqrt_sum (n+1)
        change (∑ m : Fin (n+1), 1/sqrt (L m)) ≤ 2*sqrt (((n+1:ℕ):ℝ)) at h
        rw [Nat.cast_succ] at h
        linarith only [h]
  have hScale : h*d*sqrt N ≤ 2*π := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hd2 : d^2=π/h := sq_sqrt (div_nonneg pi_pos.le hh.le)
    have hN2 := sq_sqrt hN.le
    rw [mul_pow,mul_pow,hd2,hN2]
    have hE : h^2*(π/h)*N=π*(h*N) := by field_simp [hh.ne']
    rw [hE]
    have hs : h*N ≤ 2*π := legendreStep_size_mul_le hβ n
    have hz := mul_le_mul_of_nonneg_left hs pi_pos.le
    nlinarith only [hz,sq_nonneg π]
  change h*(∑ m ∈ I, (legendreLog (min (L m) (R m)*h))^2) ≤ 128*π
  calc
    _ ≤ h*(∑ m ∈ I, (16*d)*f m) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hgo) hh.le
    _ = h*((16*d)*(∑ m ∈ I, f m)) := by simp only [Finset.mul_sum]
    _ ≤ h*((16*d)*(4*sqrt N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum (by positivity)) hh.le
    _ = 64*(h*d*sqrt N) := by ring
    _ ≤ _ := by linarith only [hScale]

theorem legendreLog_div_four_le {s : ℝ} (hs : 0 < s) (hs' : s ≤ π) :
    legendreLog (s/4) ≤ (1+log 4)*legendreLog s := by
  have h₀ := legendreLog_ge_one hs hs'
  have he : π/(s/4)=(π/s)*4 := by ring
  have hEq : legendreLog (s/4)=legendreLog s+log 4 := by
    unfold legendreLog
    rw [he,log_mul (div_ne_zero pi_ne_zero hs.ne') (by norm_num)]
    ring
  rw [hEq]
  have h₁ := mul_le_mul_of_nonneg_left h₀ (log_nonneg (by norm_num : (1:ℝ)≤4))
  nlinarith only [h₁]

theorem legendre_log_sq_size_le {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    legendreStep β n*(log ((n:ℝ)+1))^2 ≤ 32*π := by
  let N := (n:ℝ)+1
  let h := legendreStep β n
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hN' : 0 < N := one_pos.trans_le hN
  have hh := legendreStep_pos hβ n
  have hS : 0 < π/N := div_pos pi_pos hN'
  have hπ : π/N ≤ π := (div_le_iff₀ hN').mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hN pi_pos.le)
  have hL := legendreLog_sq_le_sqrt hS hπ
  have hEq : π/(π/N)=N := by simp [pi_ne_zero]
  unfold legendreLog at hL
  rw [hEq] at hL
  have hlog : 0 ≤ log N := log_nonneg hN
  have hlog' : (log N)^2 ≤ 16*sqrt N :=
    (pow_le_pow_left₀ hlog (by linarith) 2).trans hL
  have hS' : sqrt N ≤ N := by
    apply (sq_le_sq₀ (sqrt_nonneg _) hN'.le).mp
    rw [sq_sqrt hN'.le,pow_two]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hN hN'.le
  have hM := legendreStep_size_mul_le hβ n
  change h*(log N)^2 ≤ _
  calc
    _ ≤ h*(16*sqrt N) := mul_le_mul_of_nonneg_left hlog' hh.le
    _ ≤ h*(16*N) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hS' (by norm_num)) hh.le
    _ ≤ _ := by linarith only [hM]

end
end PersymmetricExtremals.Finite.CosineModel
