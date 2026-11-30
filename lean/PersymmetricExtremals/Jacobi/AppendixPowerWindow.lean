import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

namespace PersymmetricExtremals

open Real Set MeasureTheory
noncomputable section

/-- Real powers preserve a two-sided comparison at a fixed relative scale. -/
theorem positive_power_comparison {x y a b : ℝ} (hy : 0<y) (ha : 0<a)
    (hL : a*y≤x) (hU : x≤b*y) (r : ℝ) :
    min (a^r) (b^r)*y^r≤x^r ∧ x^r≤max (a^r) (b^r)*y^r := by
  have hx : 0<x := (mul_pos ha hy).trans_le hL
  have hb : 0<b := pos_of_mul_pos_left (hx.trans_le hU) hy.le
  have hyPow := rpow_nonneg hy.le r
  by_cases hr : 0≤r
  · constructor
    · calc
        _ ≤ a^r*y^r := mul_le_mul_of_nonneg_right (min_le_left _ _) hyPow
        _ = (a*y)^r := (mul_rpow ha.le hy.le).symm
        _ ≤ _ := rpow_le_rpow (mul_nonneg ha.le hy.le) hL hr
    · calc
        _ ≤ (b*y)^r := rpow_le_rpow hx.le hU hr
        _ = b^r*y^r := mul_rpow hb.le hy.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hyPow
  · have hr₀ := le_of_lt (lt_of_not_ge hr)
    constructor
    · calc
        _ ≤ b^r*y^r := mul_le_mul_of_nonneg_right (min_le_right _ _) hyPow
        _ = (b*y)^r := (mul_rpow hb.le hy.le).symm
        _ ≤ _ := rpow_le_rpow_of_nonpos hx hU hr₀
    · calc
        _ ≤ (a*y)^r := rpow_le_rpow_of_nonpos (mul_pos ha hy) hL hr₀
        _ = a^r*y^r := mul_rpow ha.le hy.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hyPow

theorem intervalIntegrable_abs_rpow {r : ℝ} (hr : -1<r) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x|^r) volume a b := by
  let M := max |a| |b|
  have hM : 0≤M := (abs_nonneg _).trans (le_max_left _ _)
  have hp : IntervalIntegrable (fun x : ℝ => x^r) volume 0 M :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have h₁ : IntervalIntegrable (fun x : ℝ => |x|^r) volume 0 M := by
    apply hp.congr_uIoo
    intro x hx
    rw [uIoo_of_le hM] at hx
    dsimp only
    rw [abs_of_nonneg hx.1.le]
  have hNeg : IntervalIntegrable (fun x : ℝ => (-x)^r) volume (-M) 0 := by
    simpa only [neg_zero] using ((IntervalIntegrable.iff_comp_neg
      (f := fun x : ℝ => x^r) (a := (0:ℝ)) (b := M)).mp hp).symm
  have h₂ : IntervalIntegrable (fun x : ℝ => |x|^r) volume (-M) 0 := by
    apply hNeg.congr_uIoo
    intro x hx
    rw [uIoo_of_le (neg_nonpos.mpr hM)] at hx
    dsimp only
    rw [abs_of_nonpos hx.2.le]
  apply (h₂.trans h₁).mono_set
  rw [uIcc_of_le (by linarith only [hM] : -M≤M)]
  exact uIcc_subset_Icc (abs_le.mp (le_max_left _ _)) (abs_le.mp (le_max_right _ _))

private theorem integral_abs_rpow_positive {r s : ℝ} (hr : -1<r) (hs : 0≤s) :
    (∫ x in (0:ℝ)..s, |x|^r)=s^(r+1)/(r+1) := by
  calc
    _ = ∫ x in (0:ℝ)..s, x^r := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hs] at hx
      dsimp only
      rw [abs_of_nonneg hx.1]
    _ = _ := by
      rw [integral_rpow (Or.inl hr),zero_rpow (by linarith only [hr]),sub_zero]

theorem integral_abs_rpow_symmetric {r s : ℝ} (hr : -1<r) (hs : 0≤s) :
    (∫ x in (-s)..s, |x|^r)=2*s^(r+1)/(r+1) := by
  have hNeg : (∫ x in (-s)..(0:ℝ), |x|^r)=∫ x in (0:ℝ)..s, |x|^r := by
    simpa only [neg_zero,abs_neg] using (intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => |x|^r) (a := (0:ℝ)) (b := s)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_rpow hr (-s) 0) (intervalIntegrable_abs_rpow hr 0 s),
    hNeg,integral_abs_rpow_positive hr hs]
  ring

private theorem abs_power_window_mono {r a b c d : ℝ} (hr : -1<r)
    (ha : c≤a) (hab : a≤b) (hb : b≤d) :
    (∫ x in a..b, |x|^r)≤∫ x in c..d, |x|^r := by
  apply intervalIntegral.integral_mono_interval ha hab hb _ (intervalIntegrable_abs_rpow hr c d)
  exact Filter.Eventually.of_forall fun x => rpow_nonneg (abs_nonneg x) r

/-- The power integral on a translated interval has the scale of its width and distance to zero. -/
theorem appendix_power_window_comparison {r : ℝ} (hr : -1<r) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ t δ : ℝ, 0≤t → 0<δ →
      c*δ*(t+δ)^r≤(∫ x in t-δ..t+δ, |x|^r) ∧
      (∫ x in t-δ..t+δ, |x|^r)≤C*δ*(t+δ)^r := by
  let L := min ((1/3:ℝ)^r) 1
  let U := max ((1/3:ℝ)^r) 1
  let C := max (2*U) (6/(r+1))
  have hL : 0<L := lt_min (rpow_pos_of_pos (by norm_num) _) zero_lt_one
  have hU : 0<U := zero_lt_one.trans_le (le_max_right _ _)
  have hr₁ : 0<r+1 := by linarith only [hr]
  refine ⟨L/2,C,by positivity,(mul_pos (by norm_num) hU).trans_le (le_max_left _ _),?_⟩
  intro t δ ht hδ
  let s := t+δ
  have hs : 0<s := add_pos_of_nonneg_of_pos ht hδ
  have hPow : 0<s^r := rpow_pos_of_pos hs _
  have hT : t-δ≤s := by dsimp only [s]; linarith only [hδ]
  have hBracket (x : ℝ) (hLo : (1/3:ℝ)*s≤x) (hUp : x≤s) :
      L*s^r≤|x|^r ∧ |x|^r≤U*s^r := by
    have hx : 0≤x := (mul_nonneg (by norm_num) hs.le).trans hLo
    rw [abs_of_nonneg hx]
    simpa only [L,U,one_rpow] using positive_power_comparison (b := (1:ℝ)) hs (by norm_num)
      hLo (by simpa only [one_mul] using hUp) r
  have hLower (a : ℝ) (ha : (1/3:ℝ)*s≤a) (ha' : t-δ≤a) (ha'' : δ/2≤s-a) :
      (L/2)*δ*s^r≤∫ x in t-δ..s, |x|^r := by
    have hab : a≤s := le_of_sub_nonneg ((half_pos hδ).le.trans ha'')
    calc
      _ = (δ/2)*(L*s^r) := by ring
      _ ≤ (s-a)*(L*s^r) := mul_le_mul_of_nonneg_right ha'' (mul_nonneg hL.le hPow.le)
      _ = ∫ _ in a..s, L*s^r := by simp only [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ ∫ x in a..s, |x|^r :=
        intervalIntegral.integral_mono_on hab intervalIntegrable_const (intervalIntegrable_abs_rpow hr a s)
          (fun x hx => (hBracket x (ha.trans hx.1) hx.2).1)
      _ ≤ _ := abs_power_window_mono hr ha' hab le_rfl
  change (L/2)*δ*s^r≤(∫ x in t-δ..s, |x|^r) ∧ (∫ x in t-δ..s, |x|^r)≤C*δ*s^r
  by_cases h : 2*δ≤t
  · have ha : (1/3:ℝ)*s≤t-δ := by dsimp only [s]; linarith only [h]
    refine ⟨hLower (t-δ) ha le_rfl (by dsimp only [s]; linarith only [hδ]),?_⟩
    calc
      _ ≤ ∫ _ in t-δ..s, U*s^r :=
        intervalIntegral.integral_mono_on hT (intervalIntegrable_abs_rpow hr (t-δ) s)
          intervalIntegrable_const (fun x hx => (hBracket x (ha.trans hx.1) hx.2).2)
      _ = (2*U)*δ*s^r := by simp only [intervalIntegral.integral_const,smul_eq_mul]; dsimp only [s]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le) hPow.le
  · have ht' := lt_of_not_ge h
    have hNeg : -s≤t-δ := by dsimp only [s]; linarith only [ht]
    have hSmall : s≤3*δ := by dsimp only [s]; linarith only [ht']
    refine ⟨hLower (s/2) (by linarith only [hs])
      (by dsimp only [s]; linarith only [ht',hδ]) (by dsimp only [s]; linarith only [ht]),?_⟩
    calc
      _ ≤ ∫ x in (-s)..s, |x|^r := abs_power_window_mono hr hNeg hT le_rfl
      _ = 2*s^(r+1)/(r+1) := integral_abs_rpow_symmetric hr hs.le
      _ = (2/(r+1))*s*s^r := by rw [rpow_add hs,rpow_one]; ring
      _ ≤ (2/(r+1))*(3*δ)*s^r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall (by positivity)) hPow.le
      _ = (6/(r+1))*δ*s^r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le) hPow.le

end
end PersymmetricExtremals
