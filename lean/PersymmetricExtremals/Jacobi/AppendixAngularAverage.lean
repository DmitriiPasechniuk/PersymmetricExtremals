import PersymmetricExtremals.Jacobi.AppendixAngularWeight

namespace PersymmetricExtremals

open Real Set MeasureTheory
noncomputable section

private theorem angular_window_integral_compare {a b l u L U : ℝ} (hLU : l≤u)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume l u)
    (h : ∀ x∈Icc l u, L*g x≤appendixAngularWeight a b x ∧ appendixAngularWeight a b x≤U*g x) :
    L*(∫ x in l..u, g x)≤(∫ x in l..u, appendixAngularWeight a b x) ∧
      (∫ x in l..u, appendixAngularWeight a b x)≤U*(∫ x in l..u, g x) := by
  have hF : IntervalIntegrable (appendixAngularWeight a b) volume l u := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hLU).mpr
    have hIg := (intervalIntegrable_iff_integrableOn_Icc_of_le hLU).mp (hg.const_mul U)
    apply hIg.mono' (appendix_angular_weight_measurable a b).aestronglyMeasurable
    apply (ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc l u))).mono
    intro x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (appendix_angular_weight_nonneg a b x)]
    exact (h x hx).2
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on hLU (hg.const_mul L) hF (fun x hx => (h x hx).1),
    intervalIntegral.integral_mono_on hLU hF (hg.const_mul U) (fun x hx => (h x hx).2)⟩

private theorem interval_scale_multiply {y B I c C l u : ℝ} (hB : 0≤B)
    (hc : 0≤c) (hC : 0≤C) (hl : 0<l) (hu : 0<u)
    (hY₁ : l≤y) (hY₂ : y≤u) (hI₁ : c*B≤I) (hI₂ : I≤C*B) :
    (c/u)*(B*y)≤I ∧ I≤(C/l)*(B*y) := by
  constructor
  · calc
      _ ≤ (c/u)*(B*u) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hY₂ hB) (div_nonneg hc hu.le)
      _ = c*B := by field_simp [hu.ne']
      _ ≤ _ := hI₁
  · calc
      _ ≤ C*B := hI₂
      _ = (C/l)*(B*l) := by field_simp [hl.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY₁ hB) (div_nonneg hC hl.le)

private theorem angular_regular_distance_power (r : ℝ) :
    ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ x∈Icc (1:ℝ) (π+1), l≤x^r ∧ x^r≤u := by
  let l := min (1:ℝ) ((π+1)^r)
  let u := max (1:ℝ) ((π+1)^r)
  have h : 0<(π+1)^r := rpow_pos_of_pos (by positivity) _
  refine ⟨l,u,lt_min zero_lt_one h,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx
  simpa only [one_rpow,mul_one,l,u] using positive_power_comparison (y := (1:ℝ))
    (a := 1) (b := π+1) zero_lt_one zero_lt_one (by simpa only [one_mul] using hx.1)
    (by simpa only [mul_one] using hx.2) r

private theorem angular_window_near {a b : ℝ} (ha : -1<a) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ t δ : ℝ, t∈Icc (0:ℝ) 1 → 0<δ → δ≤1/2 →
      c*δ*((t+δ)^a*(π-t+δ)^b)≤(∫ x in t-δ..t+δ, appendixAngularWeight a b x) ∧
      (∫ x in t-δ..t+δ, appendixAngularWeight a b x)≤C*δ*((t+δ)^a*(π-t+δ)^b) := by
  obtain ⟨L,U,hL,hU,hW⟩ := appendix_angular_weight_near a b
  obtain ⟨p,q,hp,hq,hP⟩ := appendix_power_window_comparison ha
  obtain ⟨l,u,hl,hu,hD⟩ := angular_regular_distance_power b
  refine ⟨(L*p)/u,(U*q)/l,by positivity,by positivity,?_⟩
  intro t δ ht hδ hδ'
  let I := ∫ x in t-δ..t+δ, appendixAngularWeight a b x
  let J := ∫ x in t-δ..t+δ, |x|^a
  let B := δ*(t+δ)^a
  let y := (π-t+δ)^b
  have hB : 0≤B := mul_nonneg hδ.le (rpow_nonneg (add_nonneg ht.1 hδ.le) _)
  have hT : t-δ≤t+δ := by linarith only [hδ]
  obtain ⟨hMainL,hMainU⟩ := angular_window_integral_compare (a := a) (b := b) (L := L) (U := U)
    hT (intervalIntegrable_abs_rpow ha (t-δ) (t+δ)) (by
      intro x hx
      apply hW x
      exact abs_le.mpr ⟨by linarith only [hx.1,ht.1,hδ'],by linarith only [hx.2,ht.2,hδ']⟩)
  have hPoly₁ : (L*p)*B≤I := by
    have h : p*B≤J := by
      have H := (hP t δ ht.1 hδ).1
      dsimp only [B,J]
      exact (by ring : p*(δ*(t+δ)^a)=p*δ*(t+δ)^a).le.trans H
    exact (by ring : (L*p)*B=L*(p*B)).le.trans
      ((mul_le_mul_of_nonneg_left h hL.le).trans hMainL)
  have hPoly₂ : I≤(U*q)*B := by
    have h : J≤q*B := by
      have H := (hP t δ ht.1 hδ).2
      dsimp only [B,J]
      exact H.trans_eq (by ring)
    exact (hMainU.trans (mul_le_mul_of_nonneg_left h hU.le)).trans_eq (by ring)
  obtain ⟨hY₁,hY₂⟩ := hD (π-t+δ)
    ⟨by linarith only [ht.2,hδ,pi_gt_three],by linarith only [ht.1,hδ']⟩
  obtain ⟨hLo,hUp⟩ := interval_scale_multiply hB (mul_nonneg hL.le hp.le) (mul_nonneg hU.le hq.le)
    hl hu hY₁ hY₂ hPoly₁ hPoly₂
  have hForm : B*y=δ*((t+δ)^a*(π-t+δ)^b) := by dsimp only [B,y]; ring
  rw [hForm] at hLo hUp
  exact ⟨(by ring : (L*p)/u*δ*((t+δ)^a*(π-t+δ)^b)=
      (L*p)/u*(δ*((t+δ)^a*(π-t+δ)^b))).le.trans hLo,
    hUp.trans_eq (by ring)⟩

private theorem angular_window_middle (a b : ℝ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ t δ : ℝ, t∈Icc (1:ℝ) (π-1) → 0<δ → δ≤1/2 →
      c*δ*((t+δ)^a*(π-t+δ)^b)≤(∫ x in t-δ..t+δ, appendixAngularWeight a b x) ∧
      (∫ x in t-δ..t+δ, appendixAngularWeight a b x)≤C*δ*((t+δ)^a*(π-t+δ)^b) := by
  obtain ⟨L,U,hL,hU,hW⟩ := appendix_angular_weight_middle a b
  obtain ⟨la,ua,hla,hua,hA⟩ := angular_regular_distance_power a
  obtain ⟨lb,ub,hlb,hub,hB⟩ := angular_regular_distance_power b
  refine ⟨2*L/(ua*ub),2*U/(la*lb),by positivity,by positivity,?_⟩
  intro t δ ht hδ hδ'
  let I := ∫ x in t-δ..t+δ, appendixAngularWeight a b x
  let y := (t+δ)^a*(π-t+δ)^b
  have hT : t-δ≤t+δ := by linarith only [hδ]
  obtain ⟨hMainL,hMainU⟩ := angular_window_integral_compare (a := a) (b := b) (L := L) (U := U)
    hT (g := fun _ => (1:ℝ)) intervalIntegrable_const (by
      intro x hx
      simp only [mul_one]
      exact hW x ⟨by linarith only [hx.1,ht.1,hδ'],by linarith only [hx.2,ht.2,hδ']⟩)
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hMainL hMainU
  have hI₁ : (2*L)*δ≤I := (by ring : (2*L)*δ=L*((t+δ)-(t-δ))).le.trans hMainL
  have hI₂ : I≤(2*U)*δ := hMainU.trans_eq (by ring)
  have hta : t+δ∈Icc (1:ℝ) (π+1) :=
    ⟨by linarith only [ht.1,hδ],by linarith only [ht.2,hδ']⟩
  have htb : π-t+δ∈Icc (1:ℝ) (π+1) :=
    ⟨by linarith only [ht.2,hδ],by linarith only [ht.1,hδ']⟩
  have hY₁ : la*lb≤y := mul_le_mul (hA _ hta).1 (hB _ htb).1 hlb.le
    (rpow_nonneg (zero_le_one.trans hta.1) _)
  have hY₂ : y≤ua*ub := mul_le_mul (hA _ hta).2 (hB _ htb).2
    (rpow_nonneg (zero_le_one.trans htb.1) _) hua.le
  obtain ⟨hLo,hUp⟩ := interval_scale_multiply hδ.le (mul_nonneg (by norm_num) hL.le)
    (mul_nonneg (by norm_num) hU.le) (mul_pos hla hlb) (mul_pos hua hub) hY₁ hY₂ hI₁ hI₂
  exact ⟨(by ring : 2*L/(ua*ub)*δ*y=(2*L/(ua*ub))*(δ*y)).le.trans hLo,
    hUp.trans_eq (by ring)⟩

/-- Uniform two-sided control of the averaging windows in (A.18). -/
theorem appendix_angular_window_scale {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ t δ : ℝ, |t|≤π → 0<δ → δ≤1/2 →
      c*δ*((|t|+δ)^a*(π-|t|+δ)^b)≤(∫ x in t-δ..t+δ, appendixAngularWeight a b x) ∧
      (∫ x in t-δ..t+δ, appendixAngularWeight a b x)≤C*δ*((|t|+δ)^a*(π-|t|+δ)^b) := by
  obtain ⟨c₁,C₁,hc₁,hC₁,hLeft⟩ := angular_window_near (b := b) ha
  obtain ⟨c₂,C₂,hc₂,hC₂,hRight⟩ := angular_window_near (b := a) hb
  obtain ⟨c₀,C₀,hc₀,hC₀,hMiddle⟩ := angular_window_middle a b
  let c := min c₁ (min c₂ c₀)
  let C := max C₁ (max C₂ C₀)
  have hc : 0<c := lt_min hc₁ (lt_min hc₂ hc₀)
  have hC : 0<C := hC₁.trans_le (le_max_left _ _)
  refine ⟨c,C,hc,hC,?_⟩
  have hNonneg (t δ : ℝ) (ht : t∈Icc (0:ℝ) π) (hδ : 0<δ) (hδ' : δ≤1/2) :
      c*δ*((t+δ)^a*(π-t+δ)^b)≤(∫ x in t-δ..t+δ, appendixAngularWeight a b x) ∧
      (∫ x in t-δ..t+δ, appendixAngularWeight a b x)≤C*δ*((t+δ)^a*(π-t+δ)^b) := by
    let y := (t+δ)^a*(π-t+δ)^b
    have hY : 0≤y := mul_nonneg (rpow_nonneg (add_nonneg ht.1 hδ.le) _)
      (rpow_nonneg (add_nonneg (sub_nonneg.mpr ht.2) hδ.le) _)
    have hEnlarge {l u I : ℝ} (hl : c≤l) (hu : u≤C)
        (h : l*δ*y≤I ∧ I≤u*δ*y) : c*δ*y≤I ∧ I≤C*δ*y :=
      ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hδ.le) hY).trans h.1,
        h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hδ.le) hY)⟩
    by_cases h : t≤1
    · exact hEnlarge (min_le_left _ _) (le_max_left _ _) (hLeft t δ ⟨ht.1,h⟩ hδ hδ')
    by_cases h' : π-t≤1
    · have hReflect : (∫ x in t-δ..t+δ, appendixAngularWeight a b x)=
          ∫ x in (π-t)-δ..(π-t)+δ, appendixAngularWeight b a x := by
        have H := intervalIntegral.integral_comp_sub_left (f := appendixAngularWeight b a)
          (a := t-δ) (b := t+δ) π
        rw [show π-(t+δ)=(π-t)-δ by ring,show π-(t-δ)=(π-t)+δ by ring] at H
        simp only [appendix_angular_weight_reflect] at H
        exact H
      have H := hRight (π-t) δ ⟨sub_nonneg.mpr ht.2,h'⟩ hδ hδ'
      rw [show π-(π-t)+δ=t+δ by ring,mul_comm ((π-t+δ)^b),← hReflect] at H
      exact hEnlarge ((min_le_right _ _).trans (min_le_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)) H
    · exact hEnlarge ((min_le_right _ _).trans (min_le_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))
        (hMiddle t δ ⟨le_of_not_ge h,by linarith only [lt_of_not_ge h']⟩ hδ hδ')
  intro t δ ht hδ hδ'
  have hInt : (∫ x in t-δ..t+δ, appendixAngularWeight a b x)=
        ∫ x in |t|-δ..|t|+δ, appendixAngularWeight a b x := by
    by_cases ht₀ : 0≤t
    · rw [abs_of_nonneg ht₀]
    · rw [abs_of_nonpos (le_of_not_ge ht₀)]
      have H := intervalIntegral.integral_comp_neg (f := appendixAngularWeight a b)
        (a := t-δ) (b := t+δ)
      rw [show -(t+δ)=-t-δ by ring,show -(t-δ)=-t+δ by ring] at H
      simp_rw [show ∀ x, appendixAngularWeight a b (-x)=appendixAngularWeight a b x from
        appendix_angular_weight_even a b] at H
      exact H
  rw [hInt]
  exact hNonneg |t| δ ⟨abs_nonneg _,ht⟩ hδ hδ'

/-- The printed (A.18) with the exact periodic weight and averaged measure. -/
theorem appendix_jacobi_weight_average {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ j : ℕ, 2≤j → ∀ t : ℝ, |t|≤π →
      c*((|t|+1/(j:ℝ))^a*(π-|t|+1/(j:ℝ))^b)≤appendixAngularAverage a b j t ∧
      appendixAngularAverage a b j t≤C*((|t|+1/(j:ℝ))^a*(π-|t|+1/(j:ℝ))^b) := by
  obtain ⟨c,C,hc,hC,hA⟩ := appendix_angular_window_scale ha hb
  refine ⟨c,C,hc,hC,?_⟩
  intro j hj t ht
  let J := (j:ℝ)
  let δ := 1/J
  have hJ₂ : (2:ℝ)≤J := by dsimp only [J]; exact_mod_cast hj
  have hJ : 0<J := zero_lt_two.trans_le hJ₂
  have hδ : 0<δ := div_pos zero_lt_one hJ
  have hδ' : δ≤1/2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two hJ₂
  obtain ⟨hL,hU⟩ := hA t δ ht hδ hδ'
  let y := ((|t|+δ)^a*(π-|t|+δ)^b)
  have hF (x : ℝ) : J*(x*δ*y)=x*y := by dsimp only [δ]; field_simp [hJ.ne']
  have hL' := mul_le_mul_of_nonneg_left hL hJ.le
  have hU' := mul_le_mul_of_nonneg_left hU hJ.le
  change J*(c*δ*y)≤_ at hL'
  change _≤J*(C*δ*y) at hU'
  rw [hF] at hL' hU'
  exact ⟨hL',hU'⟩

end
end PersymmetricExtremals
