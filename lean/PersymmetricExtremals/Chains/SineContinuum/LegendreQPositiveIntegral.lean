import PersymmetricExtremals.Chains.SineContinuum.RealLegendreQ

/-! Rodrigues' integral for the real Neumann function, obtained by integration by parts. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Polynomial Set
open scoped Interval

private theorem realLegendreQ_shifted (n : ℕ) (x : ℝ) :
    realLegendreQ n x = ∫ y in (0:ℝ)..1, (shifted n).eval y / (x-1+2*y) := by
  let g (y : ℝ) := (shifted n).eval y / (x-1+2*y)
  have h := intervalIntegral.integral_comp_sub_mul (a:=(-1:ℝ)) (b:=1)
    g (show (1/2:ℝ) ≠ 0 by norm_num) (1/2)
  have he (t : ℝ) : g (1/2-1/2*t) = legendre n t / (x-t) := by
    unfold g legendre
    rw [show (1/2:ℝ)-1/2*t=(1-t)/2 by ring]
    rw [show x-1+2*((1-t)/2)=x-t by ring]
  simp_rw [he] at h
  rw [realLegendreQ_formula, h]
  norm_num [g,smul_eq_mul,← mul_assoc]

private def legendreRodriguesPolynomial (n : ℕ) : Polynomial ℝ := X^n * (1-X)^n

private theorem shifted_rodrigues (n : ℕ) :
    derivative^[n] (legendreRodriguesPolynomial n) = (n.factorial : Polynomial ℝ)*shifted n := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (factorial_mul_shiftedLegendre_eq n)
  simpa only [legendreRodriguesPolynomial,shifted,Polynomial.map_mul,Polynomial.map_natCast,
    Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,
    ← Polynomial.iterate_derivative_map] using h.symm

private theorem legendreRodrigues_polynomial_subderivative_endpoints {n k : ℕ} (hk : k < n) :
    (derivative^[k] (legendreRodriguesPolynomial n)).eval 0 = 0 ∧
      (derivative^[k] (legendreRodriguesPolynomial n)).eval 1 = 0 := by
  have hzero : (X : Polynomial ℝ)^n ∣ legendreRodriguesPolynomial n := ⟨(1-X)^n,rfl⟩
  have hone : (1-X : Polynomial ℝ)^n ∣ legendreRodriguesPolynomial n :=
    ⟨X^n, mul_comm _ _⟩
  have hk' : n-k ≠ 0 := by omega
  constructor
  · obtain ⟨q,hq⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd k hzero
    simp [hq,hk']
  · obtain ⟨q,hq⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd k hone
    simp [hq,hk']

private def legendreRodriguesMoment (n k : ℕ) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1,
    (derivative^[n-k] (legendreRodriguesPolynomial n)).eval y / (x-1+2*y)^(k+1)

private theorem legendreRodriguesMoment_step {n k : ℕ} (hk : k < n) {x : ℝ} (hx : 1 < x) :
    legendreRodriguesMoment n k x = 2*((k:ℝ)+1)*legendreRodriguesMoment n (k+1) x := by
  let p := derivative^[n-(k+1)] (legendreRodriguesPolynomial n)
  let g (y : ℝ) := 1/(x-1+2*y)^(k+1)
  let g' (y : ℝ) := -(2*((k:ℝ)+1))/(x-1+2*y)^(k+2)
  have hDen (y : ℝ) (hy : y ∈ Icc 0 1) : 0 < x-1+2*y := by linarith [hy.1]
  have hg (y : ℝ) (hy : y ∈ Icc 0 1) : HasDerivAt g (g' y) y := by
    have ha : HasDerivAt (fun t : ℝ => x-1+2*t) 2 y := by
      simpa only [id_eq,mul_one,add_comm] using
        (((hasDerivAt_id y).const_mul (2:ℝ)).add_const (x-1))
    have hd := (hasDerivAt_zpow (-((k+1:ℕ):ℤ)) (x-1+2*y)
      (Or.inl (hDen y hy).ne')).comp y ha
    have he : -((k+1:ℕ):ℤ)-1 = -((k+2:ℕ):ℤ) := by omega
    simp only [he,zpow_neg,zpow_natCast,Int.cast_neg,Int.cast_natCast] at hd
    convert hd using 1
    · funext t
      simp [g,one_div]
    · dsimp [g']
      push_cast
      ring
  have hg' : ContinuousOn g' (Icc 0 1) :=
    continuousOn_const.div (by fun_prop) fun y hy => pow_ne_zero _ (hDen y hy).ne'
  have hcc : [[(0:ℝ),1]] = Icc 0 1 := uIcc_of_le zero_le_one
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=g) (v:=fun y => p.eval y) (u':=g') (v':=fun y => p.derivative.eval y)
    (a:=(0:ℝ)) (b:=1) (fun y hy => hg y (hcc ▸ hy)) (fun y _ => p.hasDerivAt y)
    (hg'.intervalIntegrable_of_Icc zero_le_one) (p.derivative.continuous.intervalIntegrable 0 1)
  have hp := legendreRodrigues_polynomial_subderivative_endpoints (n:=n) (k:=n-(k+1)) (by omega)
  change p.eval 0 = 0 ∧ p.eval 1 = 0 at hp
  simp only [hp.1,hp.2,mul_zero,sub_self,zero_sub] at h
  calc
    _ = ∫ y in (0:ℝ)..1, g y * p.derivative.eval y := by
      unfold legendreRodriguesMoment
      rw [show n-k=(n-(k+1)).succ by omega, Function.iterate_succ_apply']
      congr 1
      funext y
      simp [g,p,div_eq_mul_inv,mul_comm]
    _ = -(∫ y in (0:ℝ)..1, g' y * p.eval y) := h
    _ = _ := by
      rw [← intervalIntegral.integral_neg,legendreRodriguesMoment,← intervalIntegral.integral_const_mul]
      congr 1
      funext y
      dsimp [g',p]
      ring

private theorem legendreRodriguesMoment_iterate (n k : ℕ) (hk : k ≤ n) {x : ℝ} (hx : 1 < x) :
    legendreRodriguesMoment n 0 x = (2:ℝ)^k * (k.factorial:ℝ) * legendreRodriguesMoment n k x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih ((Nat.le_succ k).trans hk), legendreRodriguesMoment_step (Nat.lt_of_succ_le hk) hx]
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    ring

theorem realLegendreQ_rodrigues_integral (n : ℕ) {x : ℝ} (hx : 1 < x) :
    realLegendreQ n x =
      (2:ℝ)^n * ∫ y in (0:ℝ)..1, (y*(1-y))^n / (x-1+2*y)^(n+1) := by
  have h0 : legendreRodriguesMoment n 0 x = (n.factorial:ℝ)*realLegendreQ n x := by
    rw [realLegendreQ_shifted,legendreRodriguesMoment,← intervalIntegral.integral_const_mul]
    simp only [Nat.sub_zero,shifted_rodrigues,eval_natCast_mul,Nat.zero_add,pow_one,mul_div_assoc]
  have hn : legendreRodriguesMoment n n x =
      ∫ y in (0:ℝ)..1, (y*(1-y))^n / (x-1+2*y)^(n+1) := by
    simp [legendreRodriguesMoment,legendreRodriguesPolynomial,mul_pow]
  have h := legendreRodriguesMoment_iterate n n le_rfl hx
  rw [h0,hn] at h
  apply mul_left_cancel₀ (show (n.factorial:ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n)
  rw [h]
  ring

end

end PersymmetricExtremals.Chains.SineContinuum
