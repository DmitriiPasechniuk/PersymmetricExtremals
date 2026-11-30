import PersymmetricExtremals.Finite.CosineLegendreProfileQuadrature
import PersymmetricExtremals.Finite.CosineLegendreComparison

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

private theorem legendreProfile_eq_angular (hβ : -1 < β) (m : Fin (n+1)) :
    legendreProfile β n m=angularDensity (legendreNode β n m) := by
  let z := legendreNode β n m
  have hz := legendreNode_mem hβ m
  have hs : z/π ∈ Ioo (0:ℝ) 1 := ⟨div_pos hz.1 pi_pos,(div_lt_one pi_pos).mpr hz.2⟩
  change sineDensity (z/π)=angularDensity z
  rw [sineDensity_eq_angularDensity hs,show π*(z/π)=z by field_simp [pi_ne_zero]]

private theorem angularDensity_abs_left_distance {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π) :
    let v := min s (π-s)
    |angularDensity s| ≤ 2*v*legendreLog v := by
  obtain ⟨_,_,hB⟩ := angularDensity_bounds
  dsimp only
  by_cases h : s ≤ π/2
  · rw [min_eq_left (by linarith only [h])]
    exact (hB s ⟨hs.1,h⟩).1
  · have h' : π-s ≤ s := by linarith only [lt_of_not_ge h]
    rw [min_eq_right h',← angularDensity_reflect s]
    exact (hB (π-s) ⟨sub_pos.mpr hs.2,by linarith only [lt_of_not_ge h]⟩).1

theorem legendreProfile_abs_le (hβ : -1 < β) (m : Fin (n+1)) :
    |legendreProfile β n m| ≤ 2*π := by
  rw [legendreProfile_eq_angular hβ m]
  let z := legendreNode β n m
  let d := min z (π-z)
  have hz := legendreNode_mem hβ m
  have hd : 0 < d := lt_min hz.1 (sub_pos.mpr hz.2)
  have h := angularDensity_abs_left_distance hz
  calc
    _ ≤ 2*d*legendreLog d := h
    _ ≤ 2*d*(π/d) := mul_le_mul_of_nonneg_left (legendreLog_le_pi_div hd) (by positivity)
    _ = _ := by field_simp [hd.ne']

theorem legendreProfile_endpoint_weight (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ m : Fin (n+1),
      let h := legendreStep β n
      let L := (m.val:ℝ)+1
      let R := (n:ℝ)+1-(m.val:ℝ)
      let r := min L R
      (legendreProfile β n m)^2*(1/L^2+1/R^2) ≤ C*h^2*(legendreLog (r*h))^2 := by
  let v := legendreShift β
  let M := 1+v
  let K := 1+log 4
  let C := 8*M^2*K^2
  have hv : 0 < v := legendreShift_pos hβ
  have hV : (3/8:ℝ) ≤ v := by unfold v legendreShift center betaRight; linarith only [hβ]
  have hM : 0 < M := by dsimp [M]; positivity
  have hK : 0 < K := add_pos_of_pos_of_nonneg one_pos (log_nonneg (by norm_num))
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n hn m
  dsimp only
  let h := legendreStep β n
  let z := legendreNode β n m
  let a := (m.val:ℝ)
  let b := (n:ℝ)-a
  let L := a+1
  let R := (n:ℝ)+1-a
  let r := min L R
  let u := r*h
  let d := min z (π-z)
  have hh := legendreStep_pos hβ n
  have hz := legendreNode_mem hβ m
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := by
    dsimp [b,a]
    exact sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt_succ m.isLt)
  have hL : 0 < L := by dsimp [L]; positivity
  have hRb : R=b+1 := by dsimp only [R,b]; ring
  have hR : 0 < R := by rw [hRb]; positivity
  have hr : 0 < r := lt_min hL hR
  have hu : 0 < u := mul_pos hr hh
  have hd : 0 < d := lt_min hz.1 (sub_pos.mpr hz.2)
  have hEq₁ : z=(a+v)*h := rfl
  have hEq₂ : π-z=(b+v)*h := by
    rw [← legendreStep_mul hβ n,hEq₁]
    dsimp only [b,v]
    ring
  have hlo (x : ℝ) (hx : 0 ≤ x) : (x+1)/4 ≤ x+v := by linarith only [hx,hV]
  have hup (x : ℝ) (hx : 0 ≤ x) : x+v ≤ M*(x+1) := by
    dsimp [M]
    nlinarith only [mul_nonneg hv.le hx]
  have hlo' : u/4 ≤ d := by
    have h₁ : u/4 ≤ z := by
      rw [hEq₁]
      calc
        _ = (r/4)*h := by dsimp only [u]; ring
        _ ≤ (L/4)*h := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) hh.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (hlo a ha) hh.le
    have h₂ : u/4 ≤ π-z := by
      rw [hEq₂]
      calc
        _ = (r/4)*h := by dsimp only [u]; ring
        _ ≤ (R/4)*h := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) hh.le
        _ ≤ _ := by rw [hRb]; exact mul_le_mul_of_nonneg_right (hlo b hb) hh.le
    exact le_min h₁ h₂
  have hup' : d ≤ M*u := by
    rcases le_total L R with hLR | hLR
    · refine (min_le_left _ _).trans ?_
      change z ≤ M*(min L R*h)
      rw [hEq₁,min_eq_left hLR]
      exact (mul_le_mul_of_nonneg_right (hup a ha) hh.le).trans_eq (mul_assoc _ _ _)
    · refine (min_le_right _ _).trans ?_
      change π-z ≤ M*(min L R*h)
      rw [hEq₂,min_eq_right hLR,hRb]
      exact (mul_le_mul_of_nonneg_right (hup b hb) hh.le).trans_eq (mul_assoc _ _ _)
  have hu' : u ≤ π := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have he : L+R=(n:ℝ)+2 := by dsimp [L,R]; ring
    have H := add_le_add (min_le_left L R) (min_le_right L R)
    have hm : r ≤ (n:ℝ)+2*v := by change r+r ≤ L+R at H; linarith only [he,H,hn',hV]
    exact (mul_le_mul_of_nonneg_right hm hh.le).trans_eq (legendreStep_mul hβ n)
  have hLog : legendreLog d ≤ K*legendreLog u :=
    (legendreLog_antitoneOn (div_pos hu (by norm_num)) hd hlo').trans
      (legendreLog_div_four_le hu hu')
  have hLog₀ : 0 ≤ legendreLog d := zero_le_one.trans (legendreLog_ge_one hd
    ((min_le_left _ _).trans hz.2.le))
  have hEst : |legendreProfile β n m| ≤ 2*(M*u)*(K*legendreLog u) := by
    rw [legendreProfile_eq_angular hβ m]
    refine (angularDensity_abs_left_distance hz).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hup' (by norm_num)) hLog hLog₀ (by positivity)
  have hw : 1/L^2+1/R^2 ≤ 2/r^2 := by
    have hL' := one_div_le_one_div_of_le (sq_pos_of_pos hr)
      (pow_le_pow_left₀ hr.le (min_le_left _ _) 2)
    have hR' := one_div_le_one_div_of_le (sq_pos_of_pos hr)
      (pow_le_pow_left₀ hr.le (min_le_right _ _) 2)
    linarith only [hL',hR',show 2/r^2=1/r^2+1/r^2 by ring]
  have hP : (legendreProfile β n m)^2 ≤ (2*(M*u)*(K*legendreLog u))^2 := by
    rw [← sq_abs (legendreProfile β n m)]
    exact pow_le_pow_left₀ (abs_nonneg _) hEst 2
  change (legendreProfile β n m)^2*(1/L^2+1/R^2) ≤ C*h^2*(legendreLog u)^2
  calc
    _ ≤ (2*(M*u)*(K*legendreLog u))^2*(2/r^2) :=
      mul_le_mul hP hw (by positivity) (sq_nonneg _)
    _ = _ := by dsimp only [C,u]; field_simp [hr.ne']; ring

theorem legendreProfile_weighted_error_sum (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n →
      (∑ m : Fin (n+1), (legendreProfile β n m)^2*|legendreRelativeError hβ n m|) ≤
        C*log ((n:ℝ)+1)/((n:ℝ)+1) := by
  obtain ⟨A,hA,hA'⟩ := legendreRelativeError_bound hβ
  obtain ⟨B,hB,hB'⟩ := legendreProfile_endpoint_weight hβ
  let C := A*(2*π)^2+(A*B)*(256*π^2)/log 2
  have hlog₂ := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n hn
  let h := legendreStep β n
  let N := (n:ℝ)+1
  let p (m : Fin (n+1)) := (legendreProfile β n m)^2
  let t (m : Fin (n+1)) :=
    (legendreLog (min ((m.val:ℝ)+1) ((n:ℝ)+1-(m.val:ℝ))*h))^2
  have hh := legendreStep_pos hβ n
  have hN : 0 < N := by dsimp [N]; positivity
  have hN₂ : 2 ≤ N := by
    have h := (show (1:ℝ) ≤ n by exact_mod_cast hn)
    dsimp [N]
    linarith only [h]
  have hlog := log_le_log (by norm_num : (0:ℝ)<2) hN₂
  have hlog₀ : 0 ≤ log N := hlog₂.le.trans hlog
  have hbulk (m : Fin (n+1)) : p m ≤ (2*π)^2 := by
    dsimp only [p]
    rw [← sq_abs (legendreProfile β n m)]
    exact pow_le_pow_left₀ (abs_nonneg _) (legendreProfile_abs_le hβ m) 2
  have hpart (m : Fin (n+1)) :
      p m*|legendreRelativeError hβ n m| ≤ A*(2*π)^2*(log N/N^2)+(A*B*h^2)*t m := by
    let w := 1/((m.val:ℝ)+1)^2+1/((n:ℝ)+1-(m.val:ℝ))^2
    have hq := mul_le_mul_of_nonneg_left (hA' n m) (show 0 ≤ p m from sq_nonneg _)
    have hb := mul_le_mul_of_nonneg_right (hbulk m) (show 0 ≤ log N/N^2 by positivity)
    have hw : p m*w ≤ B*h^2*t m := hB' n hn m
    have he₁ := mul_le_mul_of_nonneg_left hb hA.le
    have he₂ := mul_le_mul_of_nonneg_left hw hA.le
    change p m*|legendreRelativeError hβ n m| ≤ p m*(A*(log N/N^2+1/((m.val:ℝ)+1)^2+
      1/((n:ℝ)+1-(m.val:ℝ))^2)) at hq
    have he : log N/N^2+1/((m.val:ℝ)+1)^2+1/((n:ℝ)+1-(m.val:ℝ))^2=log N/N^2+w := by
      dsimp only [w]
      ring
    rw [he] at hq
    nlinarith only [hq,he₁,he₂]
  have hstep : h ≤ (2*π)/N := (le_div_iff₀ hN).mpr (legendreStep_size_mul_le hβ n)
  have he : (A*B)*h*(128*π) ≤ ((A*B)*(256*π^2)/log 2)*(log N/N) := by
    calc
      _ ≤ ((A*B)*((2*π)/N))*(128*π) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity)) (by positivity)
      _ = (((A*B)*(256*π^2))/N)*1 := by ring
      _ ≤ (((A*B)*(256*π^2))/N)*(log N/log 2) :=
        mul_le_mul_of_nonneg_left ((one_le_div hlog₂).mpr hlog) (by positivity)
      _ = _ := by ring
  change (∑ m : Fin (n+1), p m*|legendreRelativeError hβ n m|) ≤ C*log N/N
  calc
    _ ≤ ∑ m : Fin (n+1), (A*(2*π)^2*(log N/N^2)+(A*B*h^2)*t m) :=
      Finset.sum_le_sum (fun m _ => hpart m)
    _ = A*(2*π)^2*(log N/N)+(A*B)*h*(h*(∑ m : Fin (n+1), t m)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_succ]
      have hs : (∑ m : Fin (n+1), (A*B*h^2)*t m) =
          (A*B*h^2)*(∑ m : Fin (n+1), t m) := (Finset.mul_sum _ _ _).symm
      rw [hs]
      change N*(A*(2*π)^2*(log N/N^2))+(A*B*h^2)*(∑ m : Fin (n+1), t m)=_
      field_simp [hN.ne']
    _ ≤ A*(2*π)^2*(log N/N)+(A*B)*h*(128*π) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (legendreProfile_log_sum_le hβ n hn Finset.univ) (by positivity))
    _ ≤ A*(2*π)^2*(log N/N)+((A*B)*(256*π^2)/log 2)*(log N/N) :=
      add_le_add le_rfl he
    _ = _ := by dsimp only [C]; ring

theorem legendreRelativeError_uniform_bound (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ m : Fin (n+1), |legendreRelativeError hβ n m| ≤ C := by
  obtain ⟨A,hA,hA'⟩ := legendreRelativeError_bound hβ
  refine ⟨3*A,by positivity,?_⟩
  intro n m
  let N := (n:ℝ)+1
  let L := (m.val:ℝ)+1
  let R := (n:ℝ)+1-(m.val:ℝ)
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hn : 0 < N := one_pos.trans_le hN
  have hL : 1 ≤ L := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hR : 1 ≤ R := by
    have h : (m.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    dsimp only [R]
    linarith only [h]
  have hlog : log N/N^2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hn)).mpr
    have h := log_le_sub_one_of_pos hn
    have hN₂ := mul_le_mul_of_nonneg_right hN hn.le
    nlinarith only [h,hN₂]
  have hl : 1/L^2 ≤ 1 := (div_le_one (sq_pos_of_pos (one_pos.trans_le hL))).mpr (one_le_pow₀ hL)
  have hr : 1/R^2 ≤ 1 := (div_le_one (sq_pos_of_pos (one_pos.trans_le hR))).mpr (one_le_pow₀ hR)
  refine (hA' n m).trans ?_
  have H : log N/N^2+1/L^2+1/R^2 ≤ 3 := by linarith only [hlog,hl,hr]
  simpa only [mul_comm (3:ℝ) A] using mul_le_mul_of_nonneg_left H hA.le

end
end PersymmetricExtremals.Finite.CosineModel
