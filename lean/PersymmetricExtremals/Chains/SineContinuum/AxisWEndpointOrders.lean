import PersymmetricExtremals.Chains.SineContinuum.AxisCoefficientDecay
import PersymmetricExtremals.Chains.SineContinuum.AxisLegendreDerivativeBounds

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

theorem axis_sinh_le_two_mul {u : ℝ} (hu : 0 < u) (h1 : u ≤ 1) : sinh u ≤ 2*u := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope sinh cosh hu
    continuous_sinh.continuousOn (fun x _ => hasDerivAt_sinh x)
  rw [sinh_zero, sub_zero, sub_zero] at hcd
  have hcosh : cosh c ≤ 2 := by
    have hc1 : cosh c ≤ cosh 1 := cosh_le_cosh.mpr (by
      rw [abs_of_pos hc.1, abs_one]; linarith only [hc.2, h1])
    have he := Real.exp_one_lt_d9
    have hn : exp (-1:ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    rw [cosh_eq (1:ℝ)] at hc1
    linarith only [hc1, he, hn]
  have := (eq_div_iff hu.ne').mp hcd
  nlinarith [this, hcosh]

theorem axis_one_le_sinh_one : 1 ≤ sinh 1 := by
  rw [sinh_eq]
  have he := Real.exp_one_gt_d9
  have hm : exp (-1:ℝ) = (exp 1)⁻¹ := exp_neg 1
  rw [hm]
  have hp : 0 < exp (1:ℝ) := exp_pos 1
  rw [le_div_iff₀ (by norm_num), le_sub_iff_add_le, ← le_sub_iff_add_le']
  rw [inv_le_iff_one_le_mul₀ hp]
  nlinarith [he]

/-- The exact second derivative of the Legendre weight in terms of `Q` and `Q'`. -/
theorem axisLegendreW_second_deriv_Q (n : ℕ) {u : ℝ} (hu : 0 < u) :
    let s := sinh u
    let q := realLegendreQ n (cosh u)
    let Q' := deriv (realLegendreQ n) (cosh u)
    deriv (deriv (axisLegendreW n)) u =
      s*q^2/2+2*s*cosh u*q*Q'+2*s^3*Q'^2+2*((n:ℝ)+1/2)^2*s*q^2 := by
  intro s q Q'
  have hs : 0 < s := sinh_pos_iff.mpr hu
  set v := sqrt s
  have hv : v^2 = s := sq_sqrt hs.le
  have hM : axisLegendreMode n u = v*q := rfl
  have hc : cosh u^2 = 1+s^2 := by
    have := cosh_sq_sub_sinh_sq u; simp only [s]; linarith only [this]
  rw [axisLegendreW_second_deriv_formula n hu, axisLegendreMode_deriv_formula n hu,
    axisLegendreW_formula n hu, hM]
  change 2*(cosh u/(2*s)*(v*q)+(v*s)*Q')^2+2*(((n:ℝ)+1/2)^2-1/(4*s^2))*(s*q^2) = _
  have key : 2*(cosh u/(2*s)*(v*q)+(v*s)*Q')^2+2*(((n:ℝ)+1/2)^2-1/(4*s^2))*(s*q^2) -
      (s*q^2/2+2*s*cosh u*q*Q'+2*s^3*Q'^2+2*((n:ℝ)+1/2)^2*s*q^2) =
      (cosh u^2-(1+s^2))*q^2/(2*s)+(v^2-s)*(cosh u^2*q^2/(2*s^2)+2*cosh u*q*Q'+2*s^2*Q'^2) := by
    field_simp
    ring
  rw [hc, hv, sub_self, sub_self, zero_mul, zero_div, zero_add] at key
  linarith only [key]

theorem axisLegendreW_deriv_Q (n : ℕ) {u : ℝ} (hu : 0 < u) :
    deriv (axisLegendreW n) u = cosh u*realLegendreQ n (cosh u)^2 +
      2*sinh u*realLegendreQ n (cosh u)*(sinh u*deriv (realLegendreQ n) (cosh u)) := by
  have hs : 0 < sinh u := sinh_pos_iff.mpr hu
  set v := sqrt (sinh u)
  have hv : v^2 = sinh u := sq_sqrt hs.le
  have hM : axisLegendreMode n u = v*realLegendreQ n (cosh u) := rfl
  rw [axisLegendreW_deriv_formula n hu, axisLegendreMode_deriv_formula n hu, hM]
  have key : 2*(v*realLegendreQ n (cosh u))*(cosh u/(2*sinh u)*(v*realLegendreQ n (cosh u))+
      (v*sinh u)*deriv (realLegendreQ n) (cosh u)) -
      (cosh u*realLegendreQ n (cosh u)^2 +
        2*sinh u*realLegendreQ n (cosh u)*(sinh u*deriv (realLegendreQ n) (cosh u))) =
      (v^2-sinh u)*(cosh u*realLegendreQ n (cosh u)^2/sinh u+
        2*realLegendreQ n (cosh u)*sinh u*deriv (realLegendreQ n) (cosh u)) := by
    field_simp
  rw [hv, sub_self, zero_mul] at key
  linarith only [key]

/-- The orders of `W_n`, `W_n'` and `W_n''` at the origin, with `L = log u⁻¹`. -/
theorem axisLegendreW_small_orders (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ u ∈ Ioo 0 δ,
      |axisLegendreW n u| ≤ C*u*log u⁻¹^2 ∧
      |deriv (axisLegendreW n) u| ≤ C*log u⁻¹^2 ∧
      |deriv (deriv (axisLegendreW n)) u| ≤ C*log u⁻¹/u := by
  obtain ⟨C₁, hC₁, hQ'⟩ := realLegendreQ_derivative_resolvent_bound n
  set ν := (n:ℝ)+1/2
  have hν : 1/2 ≤ ν := by simp only [ν]; linarith [Nat.cast_nonneg (α := ℝ) n]
  set C := 72*(1/2+2*ν^2)+24*C₁+2*C₁^2+72+12*C₁
  refine ⟨exp (-1), exp_pos _, C, by positivity, fun u hu => ?_⟩
  have hu0 := hu.1
  have hu1 : u < 1 := hu.2.trans (exp_lt_one_iff.mpr (by norm_num))
  set L := log u⁻¹
  have hL : 1 < L := by
    simp only [L]
    rw [log_inv, lt_neg]
    exact (log_lt_iff_lt_exp hu0).mpr hu.2
  set s := sinh u
  have hs : 0 < s := sinh_pos_iff.mpr hu0
  have hsu : u ≤ s := Real.self_le_sinh_iff.mpr hu0.le
  have hs2 : s ≤ 2*u := axis_sinh_le_two_mul hu0 hu1.le
  have hcosh : cosh u ≤ 2 := by
    have h := cosh_le_cosh.mpr (show |u| ≤ |(1:ℝ)| by
      rw [abs_of_pos hu0, abs_one]; exact hu1.le)
    have he := Real.exp_one_lt_d9
    have hn : exp (-1:ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    rw [cosh_eq (1:ℝ)] at h
    linarith only [h, he, hn]
  have hc0 : 0 < cosh u := cosh_pos u
  set q := realLegendreQ n (cosh u)
  have hq0 : 0 < q := realLegendreQ_cosh_pos n hu0
  have hqL : q ≤ 6*L := by
    have h := (realLegendreQ_heine_log_bound n hu0).2.2.2
    change q ≤ 2*(1+legendreLogPlus (1/(ν*u))) at h
    have hlp : legendreLogPlus (1/(ν*u)) ≤ log 2+L := by
      unfold legendreLogPlus
      apply max_le
      · have h2 : 1/(ν*u) ≤ 2*u⁻¹ := by
          rw [div_le_iff₀ (by positivity)]
          have : 1 ≤ 2*ν := by linarith only [hν]
          calc (1:ℝ) ≤ 2*ν := this
            _ = 2*u⁻¹*(ν*u) := by field_simp
        calc log (1/(ν*u)) ≤ log (2*u⁻¹) := log_le_log (by positivity) h2
          _ = log 2+L := log_mul (by norm_num) (by positivity)
      · have := Real.log_pos (by norm_num : (1:ℝ) < 2); linarith only [this, hL]
    have hl2 : log (2:ℝ) ≤ 1 := by have := Real.log_two_lt_d9; linarith only [this]
    linarith only [h, hlp, hl2, hL]
  set Q' := deriv (realLegendreQ n) (cosh u)
  have hQ'b : |Q'| ≤ C₁/s^2 := by
    have he : cosh u^2-1 = s^2 := by have := cosh_sq_sub_sinh_sq u; simp only [s]; linarith only [this]
    have h := hQ' (cosh u) (one_lt_cosh.mpr hu0.ne')
    rwa [he] at h
  have hsQ : s*|Q'| ≤ C₁/s := by
    calc s*|Q'| ≤ s*(C₁/s^2) := mul_le_mul_of_nonneg_left hQ'b hs.le
      _ = C₁/s := by field_simp
  have hinv : 1/s ≤ 1/u := one_div_le_one_div_of_le hu0 hsu
  have huL : u*L ≤ 1 := by
    have : L ≤ u⁻¹ := (log_le_sub_one_of_pos (by positivity)).trans (by linarith only)
    calc u*L ≤ u*u⁻¹ := mul_le_mul_of_nonneg_left this hu0.le
      _ = 1 := mul_inv_cancel₀ hu0.ne'
  have hL0 : 0 ≤ L := by linarith only [hL]
  refine ⟨?_, ?_, ?_⟩
  · rw [axisLegendreW_formula n hu0]
    rw [abs_of_nonneg (by positivity)]
    have hm : s*q^2 ≤ (2*u)*(6*L)^2 :=
      mul_le_mul hs2 (pow_le_pow_left₀ hq0.le hqL 2) (by positivity) (by positivity)
    calc s*q^2 ≤ (2*u)*(6*L)^2 := hm
      _ = 72*u*L^2 := by ring
      _ ≤ C*u*L^2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hu0.le
        simp only [C]; nlinarith [sq_nonneg ν, hC₁]
  · rw [axisLegendreW_deriv_Q n hu0]
    have hA : |cosh u*q^2+2*s*q*(s*Q')| ≤ cosh u*q^2+2*s*q*(s*|Q'|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hs,
        abs_of_pos hq0, abs_two]
    have hB : 2*s*q*(s*|Q'|) ≤ 2*C₁*q := by
      calc 2*s*q*(s*|Q'|) ≤ 2*s*q*(C₁/s) := mul_le_mul_of_nonneg_left hsQ (by positivity)
        _ = 2*C₁*q := by field_simp
    have hq2 : q^2 ≤ 36*L^2 := by nlinarith [hqL, hq0]
    have hL2 : L ≤ L^2 := by nlinarith [hL]
    calc |cosh u*q^2+2*s*q*(s*Q')| ≤ cosh u*q^2+2*s*q*(s*|Q'|) := hA
      _ ≤ 2*(36*L^2)+2*C₁*(6*L) := by
          have h1 : cosh u*q^2 ≤ 2*(36*L^2) := mul_le_mul hcosh hq2 (sq_nonneg q) (by norm_num)
          have h2 : 2*C₁*q ≤ 2*C₁*(6*L) := mul_le_mul_of_nonneg_left hqL (by positivity)
          linarith only [h1, h2, hB]
      _ ≤ C*L^2 := by
          have : 2*C₁*(6*L) ≤ 12*C₁*L^2 := by nlinarith [hL2, hC₁]
          have hCdef : 72+12*C₁ ≤ C := by simp only [C]; nlinarith [sq_nonneg ν, sq_nonneg C₁]
          nlinarith [this, hCdef, sq_nonneg L]
  · rw [axisLegendreW_second_deriv_Q n hu0]
    have hq2 : q^2 ≤ 36*L^2 := by nlinarith [hqL, hq0]
    have huL2 : u*L^2 ≤ L/u := by
      rw [le_div_iff₀ hu0]
      have : u*u*L ≤ 1 := by nlinarith [huL, hu1, hL0]
      nlinarith [this, hL0]
    have hT1 : s*q^2*(1/2+2*ν^2) ≤ 72*(1/2+2*ν^2)*(L/u) := by
      calc s*q^2*(1/2+2*ν^2) ≤ (2*u)*(36*L^2)*(1/2+2*ν^2) := by gcongr
        _ = 72*(1/2+2*ν^2)*(u*L^2) := by ring
        _ ≤ 72*(1/2+2*ν^2)*(L/u) := mul_le_mul_of_nonneg_left huL2 (by positivity)
    have hT2 : |2*s*cosh u*q*Q'| ≤ 24*C₁*(L/u) := by
      have h : |2*s*cosh u*q*Q'| = 2*cosh u*q*(s*|Q'|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hs, abs_of_pos hc0,
          abs_of_pos hq0]; ring
      rw [h]
      calc 2*cosh u*q*(s*|Q'|) ≤ 2*2*(6*L)*(C₁/s) := by gcongr
        _ ≤ 2*2*(6*L)*(C₁/u) := by gcongr
        _ = 24*C₁*(L/u) := by ring
    have hT3 : 2*s^3*Q'^2 ≤ 2*C₁^2*(L/u) := by
      have h : 2*s^3*Q'^2 = 2*s*(s*|Q'|)^2 := by rw [mul_pow, sq_abs]; ring
      rw [h]
      calc 2*s*(s*|Q'|)^2 ≤ 2*s*(C₁/s)^2 := by gcongr
        _ = 2*C₁^2/s := by field_simp
        _ ≤ 2*C₁^2/u := by gcongr
        _ = 2*C₁^2*(1/u) := by ring
        _ ≤ 2*C₁^2*(L/u) := mul_le_mul_of_nonneg_left
            ((div_le_div_iff_of_pos_right hu0).mpr hL.le) (by positivity)
    have hsum : |s*q^2/2+2*s*cosh u*q*Q'+2*s^3*Q'^2+2*ν^2*s*q^2| ≤
        s*q^2*(1/2+2*ν^2)+|2*s*cosh u*q*Q'|+2*s^3*Q'^2 := by
      have e : s*q^2/2+2*s*cosh u*q*Q'+2*s^3*Q'^2+2*ν^2*s*q^2 =
          (s*q^2*(1/2+2*ν^2)+2*s^3*Q'^2)+2*s*cosh u*q*Q' := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity)]
      linarith only
    calc _ ≤ s*q^2*(1/2+2*ν^2)+|2*s*cosh u*q*Q'|+2*s^3*Q'^2 := hsum
      _ ≤ (72*(1/2+2*ν^2)+24*C₁+2*C₁^2)*(L/u) := by linarith only [hT1, hT2, hT3]
      _ ≤ C*(L/u) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simp only [C]; nlinarith [hC₁]
      _ = C*L/u := by ring

/-- Decay of `W_n`, `W_n'` and `W_n''` at infinity like `e^{-(2n+1)u}`. -/
theorem axisLegendreW_large_decay (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 2 ≤ u →
    |axisLegendreW n u| ≤ C*exp (-((2*n+1)*u)) ∧
    |deriv (axisLegendreW n) u| ≤ C*exp (-((2*n+1)*u)) ∧
    |deriv (deriv (axisLegendreW n)) u| ≤ C*exp (-((2*n+1)*u)) := by
  set ν := (n:ℝ)+1/2
  have hν : 0 < ν := by simp only [ν]; positivity
  set A := π/(2*ν)
  have hA : 0 < A := by positivity
  set B := sqrt A
  have hB : 0 < B := sqrt_pos.mpr hA
  have hBB : B^2 = A := sq_sqrt hA.le
  set y := axisLegendreMode n
  have hSO := axisLegendreMode_secondOrder n
  have hW (u : ℝ) : axisLegendreW n u = y u^2 := rfl
  have hy0 {u : ℝ} (hu : 0 < u) : 0 < y u := by
    have : y u = sqrt (sinh u)*realLegendreQ n (cosh u) := rfl
    rw [this]
    exact mul_pos (sqrt_pos.mpr (sinh_pos_iff.mpr hu)) (realLegendreQ_cosh_pos n hu)
  have hE (u : ℝ) : exp (-((2*n+1)*u)) = exp (-(ν*u))^2 := by
    rw [← exp_nat_mul]; congr 1; simp only [ν]; push_cast; ring
  have hyb {u : ℝ} (hu : 0 < u) : y u ≤ B*exp (-(ν*u)) := by
    have h := (axisLegendreW_heine_bounds n hu).1
    change y u^2 ≤ A*exp (-(2*ν*u)) at h
    have h2 : (B*exp (-(ν*u)))^2 = A*exp (-(2*ν*u)) := by
      rw [mul_pow, hBB, ← exp_nat_mul]; congr 2; push_cast; ring
    rw [← h2] at h
    exact (pow_le_pow_iff_left₀ (hy0 hu).le (by positivity) two_ne_zero).mp h
  have hpot {u : ℝ} (hu : 1 ≤ u) : 0 ≤ ν^2+axisPotential u ∧ ν^2+axisPotential u ≤ ν^2 := by
    have hs1 : 1 ≤ sinh u := axis_one_le_sinh_one.trans (sinh_le_sinh.mpr hu)
    unfold axisPotential
    have hν2 : 1/4 ≤ ν^2 := by simp only [ν]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h4 : 1/(4*sinh u^2) ≤ 1/4 := by
      apply one_div_le_one_div_of_le (by norm_num); nlinarith [hs1]
    have h5 : 0 ≤ 1/(4*sinh u^2) := by positivity
    constructor
    · have : -1/(4*sinh u^2) = -(1/(4*sinh u^2)) := by ring
      linarith only [this, h4, hν2]
    · have : -1/(4*sinh u^2) = -(1/(4*sinh u^2)) := by ring
      linarith only [this, h5]
  have hMono : MonotoneOn (deriv y) (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => (ν^2+axisPotential u)*y u)
      (convex_Ici 1) ?_ ?_ ?_
    · intro x hx
      exact ((hSO x (zero_lt_one.trans_le hx)).2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact ((hSO x (zero_lt_one.trans hx)).2).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact mul_nonneg (hpot hx.le).1 (hy0 (zero_lt_one.trans hx)).le
  have hDy {u : ℝ} (hu : 2 ≤ u) : |deriv y u| ≤ B*exp ν*exp (-(ν*u)) := by
    have hu0 : 0 < u := by linarith only [hu]
    have hDiff : ∀ x, 0 < x → HasDerivAt y (deriv y x) x :=
      fun x hx => (hSO x hx).1.hasDerivAt
    have hCont : ∀ a b, 0 < a → ContinuousOn y (Icc a b) :=
      fun a b ha x hx => (hDiff x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope y (deriv y) (show u-1 < u by linarith)
      (hCont _ _ (by linarith only [hu])) (fun x hx => hDiff x (by linarith only [hx.1, hu]))
    obtain ⟨c', hc', hcd'⟩ := exists_hasDerivAt_eq_slope y (deriv y) (show u < u+1 by linarith)
      (hCont _ _ hu0) (fun x hx => hDiff x (by linarith only [hx.1, hu]))
    rw [show u-(u-1) = 1 by ring, div_one] at hcd
    rw [show u+1-u = 1 by ring, div_one] at hcd'
    have h1 : deriv y c ≤ deriv y u :=
      hMono (show (1:ℝ) ≤ c by linarith only [hc.1, hu]) (show (1:ℝ) ≤ u by linarith only [hu])
        hc.2.le
    have h2 : deriv y u ≤ deriv y c' :=
      hMono (show (1:ℝ) ≤ u by linarith only [hu]) (show (1:ℝ) ≤ c' by linarith only [hc'.1, hu])
        hc'.1.le
    have hy1 := hyb (show 0 < u-1 by linarith only [hu])
    have hy2 := hyb (show 0 < u+1 by linarith only [hu])
    have hyu := hy0 hu0
    have hyu1 := hy0 (show 0 < u+1 by linarith only [hu])
    have hexp1 : exp (-(ν*(u-1))) = exp ν*exp (-(ν*u)) := by rw [← exp_add]; congr 1; ring
    have hexp2 : exp (-(ν*(u+1))) ≤ exp ν*exp (-(ν*u)) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith [hν])
    rw [abs_le]
    constructor
    · have : -(B*exp ν*exp (-(ν*u))) ≤ y u - y (u-1) := by
        rw [hexp1] at hy1; nlinarith [hy1, hyu]
      linarith only [this, hcd, h1]
    · have : y (u+1) - y u ≤ B*exp ν*exp (-(ν*u)) := by
        have := mul_le_mul_of_nonneg_left hexp2 hB.le
        nlinarith [hy2, hyu, this]
      linarith only [this, hcd', h2]
  set C := A*(1+2*exp (2*ν)+2*ν^2)
  refine ⟨C, by positivity, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith only [hu]
  have hyu := hy0 hu0
  have hyb' := hyb hu0
  have hdy := hDy hu
  set e := exp (-(ν*u))
  have he0 : 0 < e := exp_pos _
  have heν : exp ν ≤ exp (2*ν) := exp_le_exp.mpr (by linarith only [hν])
  have heν2 : exp ν^2 = exp (2*ν) := by rw [← exp_nat_mul]; norm_num
  have hy2 : y u^2 ≤ A*e^2 := by
    have := pow_le_pow_left₀ hyu.le hyb' 2; rw [mul_pow, hBB] at this; exact this
  have hdy2 : deriv y u^2 ≤ A*exp (2*ν)*e^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hdy 2
    rw [sq_abs, mul_pow, mul_pow, hBB, heν2] at this; exact this
  rw [hE u]
  refine ⟨?_, ?_, ?_⟩
  · rw [hW, abs_of_nonneg (sq_nonneg _)]
    calc y u^2 ≤ A*e^2 := hy2
      _ ≤ C*e^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg e)
        simp only [C]; nlinarith [exp_pos (2*ν), sq_nonneg ν]
  · rw [axisLegendreW_deriv_formula n hu0]
    have h : |2*y u*deriv y u| ≤ 2*(B*e)*(B*exp ν*e) := by
      rw [abs_mul, abs_mul, abs_two, abs_of_pos hyu]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hyb' (by norm_num)) hdy (abs_nonneg _)
        (by positivity)
    calc |2*y u*deriv y u| ≤ 2*(B*e)*(B*exp ν*e) := h
      _ = 2*A*exp ν*e^2 := by rw [← hBB]; ring
      _ ≤ C*e^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg e)
        simp only [C]; nlinarith [exp_pos ν, heν, sq_nonneg ν]
  · rw [axisLegendreW_second_deriv_formula n hu0, hW]
    have hp := hpot (show (1:ℝ) ≤ u by linarith only [hu])
    have hpe : ν^2-1/(4*sinh u^2) = ν^2+axisPotential u := by unfold axisPotential; ring
    rw [hpe]
    have hnn : 0 ≤ 2*deriv y u^2+2*(ν^2+axisPotential u)*y u^2 := by
      have := mul_nonneg hp.1 (sq_nonneg (y u)); nlinarith [sq_nonneg (deriv y u)]
    rw [abs_of_nonneg hnn]
    have h3 : (ν^2+axisPotential u)*y u^2 ≤ ν^2*(A*e^2) :=
      mul_le_mul hp.2 hy2 (sq_nonneg _) (sq_nonneg _)
    calc 2*deriv y u^2+2*(ν^2+axisPotential u)*y u^2 ≤ 2*(A*exp (2*ν)*e^2)+2*(ν^2*(A*e^2)) := by
          nlinarith [hdy2, h3]
      _ = A*(2*exp (2*ν)+2*ν^2)*e^2 := by ring
      _ ≤ C*e^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg e)
        simp only [C]; nlinarith [hA]

end
end PersymmetricExtremals.Chains.SineContinuum
