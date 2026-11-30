import PersymmetricExtremals.Finite.CosineGammaRatio
import PersymmetricExtremals.Finite.CosineGroundGamma
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.Floor.Semiring

namespace PersymmetricExtremals.Finite.CosineModel

open Real Filter
open scoped Topology
noncomputable section

private theorem cosine_tendsto_translate_atTop (s : ℝ) :
    Tendsto (fun x : ℝ => x+s) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b-s)] with x hx
  linarith only [hx]

private theorem cosine_tendsto_one_add_inv (s : ℝ) :
    Tendsto (fun x : ℝ => 1+s*x⁻¹) atTop (𝓝 (1:ℝ)) := by
  have h : Tendsto (fun x : ℝ => s*x⁻¹) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := s) (f := atTop)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).add h

private theorem cosine_tendsto_div_translate {s : ℝ} (hs : 0≤s) :
    Tendsto (fun x : ℝ => x/(x+s)) atTop (𝓝 (1:ℝ)) := by
  refine ((cosine_tendsto_one_add_inv (-s)).comp (cosine_tendsto_translate_atTop s)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have h : 0<x+s := add_pos_of_pos_of_nonneg hx hs
  change 1+(-s)*(x+s)⁻¹=x/(x+s)
  field_simp [h.ne']
  ring

/-- The Gamma ratio of one positive base and one shifted argument, scaled by the leading power. -/
def cosineNormalizedGammaShift (s x : ℝ) : ℝ := Gamma (x+s)/Gamma x/x^s

private theorem cosine_gamma_fractional_tendsto {s : ℝ} (hs : 0≤s) (hS : s<1) :
    Tendsto (cosineNormalizedGammaShift s) atTop (𝓝 1) := by
  by_cases hzero : s=0
  · subst s
    refine (tendsto_const_nhds (x := (1:ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [cosineNormalizedGammaShift,add_zero,rpow_zero,div_one,div_self (Gamma_pos_of_pos hx).ne']
  have hpos := lt_of_le_of_ne hs (Ne.symm hzero)
  have hLower : Tendsto (fun x : ℝ => (x/(x+s))^(1-s)) atTop (𝓝 1) := by
    have hc := continuousAt_rpow_const (1:ℝ) (1-s) (Or.inl one_ne_zero)
    have H := hc.tendsto.comp (cosine_tendsto_div_translate hs)
    change Tendsto (fun x : ℝ => (x/(x+s))^(1-s)) atTop (𝓝 ((1:ℝ)^(1-s))) at H
    simpa only [one_rpow] using H
  refine hLower.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hxs : 0<x+s := add_pos hx hpos
    change (x/(x+s))^(1-s)≤(Gamma (x+s)/Gamma x)/x^s
    apply (le_div_iff₀ (rpow_pos_of_pos hx _)).mpr
    rw [div_rpow hx.le hxs.le,div_mul_eq_mul_div,← rpow_add hx,sub_add_cancel,rpow_one]
    exact (gamma_fractional_shift_bounds hx hpos hS).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (div_le_one₀ (rpow_pos_of_pos hx _)).mpr (gamma_fractional_shift_bounds hx hpos hS).2

private theorem cosine_gamma_shift_successor {s : ℝ} (hs : 0≤s)
    (h : Tendsto (cosineNormalizedGammaShift s) atTop (𝓝 1)) :
    Tendsto (cosineNormalizedGammaShift (s+1)) atTop (𝓝 1) := by
  have H : Tendsto (fun x : ℝ => cosineNormalizedGammaShift s x*(1+s*x⁻¹)) atTop (𝓝 1) := by
    simpa only [one_mul] using h.mul (cosine_tendsto_one_add_inv s)
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hxs : 0<x+s := add_pos_of_pos_of_nonneg hx hs
  have hg : 0<Gamma x := Gamma_pos_of_pos hx
  have hp : 0<x^s := rpow_pos_of_pos hx _
  simp only [cosineNormalizedGammaShift,show x+(s+1)=x+s+1 by ring,
    Gamma_add_one hxs.ne',rpow_add hx,rpow_one]
  field_simp [hx.ne',hg.ne',hp.ne']

private theorem cosine_gamma_fractional_nat_shift {s : ℝ} (hs : 0≤s) (hS : s<1) (k : ℕ) :
    Tendsto (cosineNormalizedGammaShift (s+(k:ℝ))) atTop (𝓝 1) := by
  induction k with
  | zero => simpa only [Nat.cast_zero,add_zero] using cosine_gamma_fractional_tendsto hs hS
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact cosine_gamma_shift_successor (add_nonneg hs (Nat.cast_nonneg _)) ih

theorem cosine_gamma_shift_tendsto {s : ℝ} (hs : 0≤s) :
    Tendsto (cosineNormalizedGammaShift s) atTop (𝓝 1) := by
  let k := ⌊s⌋₊
  let r := s-(k:ℝ)
  have hr : 0≤r := sub_nonneg.mpr (Nat.floor_le hs)
  have hr' : r<1 := by
    dsimp only [r,k]
    linarith only [Nat.lt_floor_add_one s]
  have H := cosine_gamma_fractional_nat_shift hr hr' k
  rwa [show r+(k:ℝ)=s by dsimp only [r]; ring] at H

private def cosineNormalizedNatGammaShift (a : ℝ) (m : ℕ) : ℝ :=
  Gamma ((m:ℝ)+a)/Gamma (m:ℝ)/((m:ℝ)+1)^a

private theorem cosine_nat_gamma_shift_tendsto {a : ℝ} (ha : 0≤a) :
    Tendsto (cosineNormalizedNatGammaShift a) atTop (𝓝 1) := by
  have hNat : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hG := (cosine_gamma_shift_tendsto ha).comp hNat
  have hPow : Tendsto (fun x : ℝ => (x/(x+1))^a) atTop (𝓝 1) := by
    have hC := continuousAt_rpow_const (1:ℝ) a (Or.inl one_ne_zero)
    have H := hC.tendsto.comp (cosine_tendsto_div_translate zero_le_one)
    change Tendsto (fun x : ℝ => (x/(x+1))^a) atTop (𝓝 ((1:ℝ)^a)) at H
    simpa only [one_rpow] using H
  have H : Tendsto (fun m : ℕ => cosineNormalizedGammaShift a (m:ℝ)*((m:ℝ)/((m:ℝ)+1))^a)
      atTop (𝓝 1) := by
    simpa only [Function.comp_apply,one_mul] using hG.mul (hPow.comp hNat)
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have hx : 0<(m:ℝ) := by exact_mod_cast hm
  have hy : 0<(m:ℝ)+1 := by positivity
  have hp : 0<(m:ℝ)^a := rpow_pos_of_pos hx _
  simp only [cosineNormalizedGammaShift,cosineNormalizedNatGammaShift,div_rpow hx.le hy.le]
  field_simp [hp.ne', (rpow_pos_of_pos hy a).ne', (Gamma_pos_of_pos hx).ne']

/-- The bare Gamma quotient in the ground-state product has the printed leading power. -/
theorem cosine_ground_gamma_ratio_tendsto {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) :
    let a := γ+1/2
    let b := 2*center γ d
    let c := d+1/2
    Tendsto (fun m : ℕ =>
      (Gamma ((m:ℝ)+a)*Gamma ((m:ℝ)+b)/(Gamma ((m:ℝ)+1)*Gamma ((m:ℝ)+c)))/
      ((m:ℝ)+1)^(2*γ-1)) atTop (𝓝 1) := by
  dsimp only
  let a := γ+1/2
  let b := 2*center γ d
  let c := d+1/2
  have ha : 0<a := by dsimp only [a]; positivity
  have hb : 0<b := by dsimp only [b,center]; positivity
  have hc : 0<c := by dsimp only [c]; positivity
  have h₁ := cosine_nat_gamma_shift_tendsto ha.le
  have h₂ := cosine_nat_gamma_shift_tendsto hb.le
  have h₃ := cosine_nat_gamma_shift_tendsto zero_le_one
  have h₄ := cosine_nat_gamma_shift_tendsto hc.le
  have H : Tendsto (fun m : ℕ =>
      (cosineNormalizedNatGammaShift a m*cosineNormalizedNatGammaShift b m)/
        (cosineNormalizedNatGammaShift 1 m*cosineNormalizedNatGammaShift c m)) atTop (𝓝 1) := by
    have H' := (h₁.mul h₂).div (h₃.mul h₄) (by norm_num)
    change Tendsto (fun m : ℕ =>
      (cosineNormalizedNatGammaShift a m*cosineNormalizedNatGammaShift b m)/
        (cosineNormalizedNatGammaShift 1 m*cosineNormalizedNatGammaShift c m)) atTop
      (𝓝 ((1:ℝ)*1/(1*1))) at H'
    simpa only [one_mul,div_one] using H'
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  let x := (m:ℝ)
  let y := x+1
  have hx : 0<x := by dsimp only [x]; exact_mod_cast hm
  have hy : 0<y := by dsimp only [y]; positivity
  have hPower : y^(2*γ-1)=(y^a*y^b)/(y^(1:ℝ)*y^c) := by
    rw [← rpow_add hy,← rpow_add hy,← rpow_sub hy]
    congr 1
    dsimp only [a,b,c,center]
    ring
  change (cosineNormalizedNatGammaShift a m*cosineNormalizedNatGammaShift b m)/
      (cosineNormalizedNatGammaShift 1 m*cosineNormalizedNatGammaShift c m)=
    (Gamma (x+a)*Gamma (x+b)/(Gamma (x+1)*Gamma (x+c)))/y^(2*γ-1)
  rw [hPower]
  dsimp only [cosineNormalizedNatGammaShift,x,y]
  field_simp [(Gamma_pos_of_pos hx).ne', (Gamma_pos_of_pos (add_pos hx zero_lt_one)).ne',
    (Gamma_pos_of_pos (add_pos hx hc)).ne', (rpow_pos_of_pos hy a).ne',
    (rpow_pos_of_pos hy b).ne', (rpow_pos_of_pos hy 1).ne', (rpow_pos_of_pos hy c).ne']

end
end PersymmetricExtremals.Finite.CosineModel
