import PersymmetricExtremals.Jacobi.AppendixAngularAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Algebra.Order.Floor.Semiring

namespace PersymmetricExtremals

open Real Set MeasureTheory
noncomputable section

private theorem angular_weight_integrable_of_le {a b l u C : ℝ} (hLU : l≤u)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume l u)
    (h : ∀ t∈Icc l u, appendixAngularWeight a b t≤C*f t) :
    IntervalIntegrable (appendixAngularWeight a b) volume l u := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hLU).mpr
  have H := (intervalIntegrable_iff_integrableOn_Icc_of_le hLU).mp (hf.const_mul C)
  apply H.mono' (appendix_angular_weight_measurable a b).aestronglyMeasurable
  apply (ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc l u))).mono
  intro t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (appendix_angular_weight_nonneg a b t)]
  exact h t ht

/-- The periodic weight is locally integrable in the required exponent range. -/
theorem appendix_angular_weight_integrable {a b : ℝ} (ha : -1<a) (hb : -1<b) (l u : ℝ) :
    IntervalIntegrable (appendixAngularWeight a b) volume l u := by
  let T := 2*π
  have hPeriod := appendix_angular_weight_periodic a b
  have hT : 0<T := by dsimp only [T]; positivity
  have hNear {r s : ℝ} (hr : -1<r) : IntervalIntegrable (appendixAngularWeight r s) volume 0 1 := by
    obtain ⟨_,C,_,hC,hBound⟩ := appendix_angular_weight_near r s
    apply angular_weight_integrable_of_le zero_le_one (intervalIntegrable_abs_rpow hr 0 1) (C := C)
    intro t ht
    exact (hBound t (by rw [abs_of_nonneg ht.1]; linarith only [ht.2])).2
  obtain ⟨_,C,_,_,hMiddle⟩ := appendix_angular_weight_middle a b
  have hMi : IntervalIntegrable (appendixAngularWeight a b) volume 1 (π-1) := by
    apply angular_weight_integrable_of_le (by linarith only [pi_gt_three])
      (f := fun _ => (1:ℝ)) intervalIntegrable_const (C := C)
    intro t ht
    simpa only [mul_one] using (hMiddle t
      ⟨by linarith only [ht.1],by linarith only [ht.2]⟩).2
  have hFar : IntervalIntegrable (appendixAngularWeight a b) volume (π-1) π := by
    have H := (hNear (s := a) hb).comp_sub_left π
    have hSym : (fun t => appendixAngularWeight b a (π-t))=appendixAngularWeight a b :=
      funext (appendix_angular_weight_reflect b a)
    rw [hSym,sub_zero] at H
    exact H.symm
  have hHalf := ((hNear (s := b) ha).trans hMi).trans hFar
  have hFullRefl (t : ℝ) : appendixAngularWeight a b (T-t)=appendixAngularWeight a b t := by
    calc
      _ = appendixAngularWeight a b (-t+T) := by congr 1; ring
      _ = appendixAngularWeight a b (-t) := hPeriod (-t)
      _ = _ := appendix_angular_weight_even a b t
  have hOther : IntervalIntegrable (appendixAngularWeight a b) volume π T := by
    have H := hHalf.comp_sub_left T
    rw [funext hFullRefl,sub_zero,show T-π=π by dsimp only [T]; ring] at H
    exact H.symm
  exact hPeriod.intervalIntegrable₀ hT.ne' (hHalf.trans hOther) l u

/-- Doubling for every centered interval, with a constant depending only on the two exponents. -/
theorem jacobi_weight_doubling {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ C > (0:ℝ), ∀ t r : ℝ, 0<r →
      (∫ u in t-2*r..t+2*r, appendixAngularWeight a b u)≤
        C*(∫ u in t-r..t+r, appendixAngularWeight a b u) := by
  obtain ⟨l,U,hl,hU,hWindow⟩ := appendix_angular_window_scale ha hb
  let T := 2*π
  let w := appendixAngularWeight a b
  let I (t r : ℝ) := ∫ x in t-r..t+r, w x
  let M := ∫ x in (0:ℝ)..T, w x
  let A := max (1:ℝ) ((2:ℝ)^a)
  let B := max (1:ℝ) ((2:ℝ)^b)
  let p (s : ℝ) := min ((1/4:ℝ)^s) ((π+1)^s)
  let m := l*(1/4)*(p a*p b)
  let K := (U*2*(A*B))/l
  let C := max 4 (max K ((4*M)/m))
  have hT : 0<T := by dsimp only [T]; positivity
  have hA : 0<A := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0<B := zero_lt_one.trans_le (le_max_left _ _)
  have hp (s : ℝ) : 0<p s := lt_min (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos (by positivity) _)
  have hm : 0<m := mul_pos (mul_pos hl (by norm_num)) (mul_pos (hp a) (hp b))
  have hC : 0<C := (by norm_num : (0:ℝ)<4).trans_le (le_max_left _ _)
  have hPeriod := appendix_angular_weight_periodic a b
  have hW (x : ℝ) : 0≤w x := appendix_angular_weight_nonneg a b x
  have hInt (s t : ℝ) : IntervalIntegrable w volume s t := appendix_angular_weight_integrable ha hb s t
  have hM : 0≤M := intervalIntegral.integral_nonneg_of_forall hT.le hW
  have hMon {s t u v : ℝ} (hst : s≤t) (htu : t≤u) (huv : u≤v) :
      (∫ x in t..u, w x)≤∫ x in s..v, w x := by
    apply intervalIntegral.integral_mono_interval hst htu huv _ (hInt s v)
    exact Filter.Eventually.of_forall hW
  have hPeriodMass (t : ℝ) (k : ℕ) :
      (∫ x in t..t+(k:ℝ)*T, w x)=(k:ℝ)*M := by
    have H := hPeriod.intervalIntegral_add_zsmul_eq (k:ℤ) t hInt
    have D := hPeriod.intervalIntegral_add_eq t 0
    rw [zero_add] at D
    rw [D] at H
    simpa only [zsmul_eq_mul,Int.cast_natCast] using H
  have hStep (x r s : ℝ) (hx : 0≤x) (hr : 0<r) :
      (x+2*r)^s≤(max (1:ℝ) ((2:ℝ)^s))*(x+r)^s := by
    have hL : 1*(x+r)≤x+2*r := by rw [one_mul]; linarith only [hr]
    have hR : x+2*r≤2*(x+r) := by linarith only [hx]
    simpa only [one_rpow] using (positive_power_comparison (add_pos_of_nonneg_of_pos hx hr)
      zero_lt_one hL hR s).2
  have hLow (y s : ℝ) (hy : y∈Icc (1/4:ℝ) (π+1)) : p s≤y^s := by
    have hl₀ : (1/4:ℝ)*1≤y := by simpa only [mul_one] using hy.1
    have hu₀ : y≤(π+1)*1 := by simpa only [mul_one] using hy.2
    simpa only [p,one_rpow,mul_one] using (positive_power_comparison zero_lt_one
      (by norm_num) hl₀ hu₀ s).1
  refine ⟨C,hC,?_⟩
  intro t r hr
  obtain ⟨k,hk,_⟩ := existsUnique_add_zsmul_mem_Ioc hT t (-π)
  let τ := t+k•T
  have hτ : |τ|≤π := abs_le.mpr ⟨hk.1.le,by
    have H := hk.2
    change t+k•T≤-π+T at H
    change τ≤π
    dsimp only [T] at H
    linarith only [H]⟩
  have hShift (s : ℝ) : I t s=I τ s := by
    have H := intervalIntegral.integral_comp_add_right (f := w) (a := t-s) (b := t+s) (k•T)
    have hf (x : ℝ) : w (x+k•T)=w x := (hPeriod.zsmul k) x
    simp_rw [hf] at H
    rw [show t-s+k•T=τ-s by dsimp only [τ]; ring,
      show t+s+k•T=τ+s by dsimp only [τ]; ring] at H
    exact H
  change I t (2*r)≤C*I t r
  rw [hShift (2*r),hShift r]
  have hIN : 0≤I τ r := intervalIntegral.integral_nonneg_of_forall (by linarith only [hr]) hW
  by_cases hSmall : r≤1/4
  · let x := |τ|
    let y := π-|τ|
    let v := (x+r)^a*(y+r)^b
    have hy : 0≤y := sub_nonneg.mpr hτ
    have hV : 0≤v := mul_nonneg (rpow_nonneg (add_nonneg (abs_nonneg _) hr.le) _)
      (rpow_nonneg (add_nonneg hy hr.le) _)
    have hL : l*r*v≤I τ r := (hWindow τ r hτ hr (by linarith only [hSmall])).1
    have hU' : I τ (2*r)≤U*(2*r)*((x+2*r)^a*(y+2*r)^b) :=
      (hWindow τ (2*r) hτ (by positivity) (by linarith only [hSmall])).2
    have hR : (x+2*r)^a*(y+2*r)^b≤(A*B)*v := by
      refine (mul_le_mul (hStep x r a (abs_nonneg _) hr) (hStep y r b hy hr)
        (rpow_nonneg (by positivity) _) (by positivity)).trans_eq ?_
      dsimp only [v]
      ring
    calc
      _ ≤ U*(2*r)*((A*B)*v) := hU'.trans (mul_le_mul_of_nonneg_left hR (by positivity))
      _ = K*(l*r*v) := by dsimp only [K]; field_simp [hl.ne']
      _ ≤ K*I τ r := mul_le_mul_of_nonneg_left hL (by dsimp only [K]; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hIN
  by_cases hModerate : r≤T
  · let s : ℝ := 1/4
    have hs : 0<s := by dsimp only [s]; norm_num
    have hsR : s≤r := le_of_not_ge hSmall
    have hX : |τ|+s∈Icc (1/4:ℝ) (π+1) :=
      ⟨by dsimp only [s]; linarith only [abs_nonneg τ],by dsimp only [s]; linarith only [hτ]⟩
    have hY : π-|τ|+s∈Icc (1/4:ℝ) (π+1) :=
      ⟨by dsimp only [s]; linarith only [hτ],by dsimp only [s]; linarith only [abs_nonneg τ]⟩
    have hL₁ : m≤I τ s := by
      have H := mul_le_mul (hLow _ a hX) (hLow _ b hY) (hp b).le
        (rpow_nonneg ((by norm_num : (0:ℝ)≤1/4).trans hX.1) _)
      exact (mul_le_mul_of_nonneg_left H (mul_nonneg hl.le hs.le)).trans
        (hWindow τ s hτ hs (by dsimp only [s]; norm_num)).1
    have hL₂ : I τ s≤I τ r := hMon (by linarith only [hsR]) (by linarith only [hs]) (by linarith only [hsR])
    have hU' : I τ (2*r)≤4*M := by
      have H := hMon (s := τ-2*r) (t := τ-2*r) (u := τ+2*r) (v := τ-2*r+4*T)
        le_rfl (by linarith only [hr]) (by linarith only [hModerate])
      exact H.trans_eq (hPeriodMass (τ-2*r) 4)
    calc
      _ ≤ 4*M := hU'
      _ = ((4*M)/m)*m := by field_simp [hm.ne']
      _ ≤ ((4*M)/m)*I τ r :=
        mul_le_mul_of_nonneg_left (hL₁.trans hL₂) (div_nonneg (by positivity) hm.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hIN
  · let q := ⌊2*r/T⌋₊
    have hRT : T<r := lt_of_not_ge hModerate
    have hq₀ : (q:ℝ)*T≤2*r := (le_div_iff₀ hT).mp (Nat.floor_le (by positivity))
    have hq₁ : 2*r<((q:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (2*r/T))
    have hq : (1:ℝ)≤q := by
      by_contra! h
      linarith only [hq₁,mul_le_mul_of_nonneg_right h.le hT.le,hRT]
    have hU' : I τ (2*r)≤((4*q:ℕ):ℝ)*M := by
      have hLen₀ : 4*r≤4*(q:ℝ)*T := by
        have H := mul_le_mul_of_nonneg_right hq hT.le
        nlinarith only [hq₁,H]
      have hLen : τ+2*r≤τ-2*r+((4*q:ℕ):ℝ)*T := by push_cast; linarith only [hLen₀]
      exact (hMon le_rfl (by linarith only [hr]) hLen).trans_eq (hPeriodMass (τ-2*r) (4*q))
    have hL : (q:ℝ)*M≤I τ r :=
      (hPeriodMass (τ-r) q).symm.le.trans
        (hMon le_rfl (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hT.le))
          (by linarith only [hq₀]))
    calc
      _ ≤ ((4*q:ℕ):ℝ)*M := hU'
      _ = 4*((q:ℝ)*M) := by push_cast; ring
      _ ≤ 4*I τ r := mul_le_mul_of_nonneg_left hL (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hIN

end
end PersymmetricExtremals
