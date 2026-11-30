import PersymmetricExtremals.Jacobi.AppendixAngularKernelMass
import PersymmetricExtremals.Jacobi.AppendixAngularPolynomialConvolution

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory Filter
noncomputable section

private theorem angular_window_mono {a b : ℝ} (ha : -1<a) (hb : -1<b) (t : ℝ)
    {v w : ℝ} (hv : 0≤v) (hvw : v≤w) :
    (∫ s in t-v..t+v, appendixAngularWeight a b s)≤∫ s in t-w..t+w, appendixAngularWeight a b s := by
  exact intervalIntegral.integral_mono_interval (by linarith only [hvw]) (by linarith only [hv])
    (by linarith only [hvw]) (Eventually.of_forall (appendix_angular_weight_nonneg a b))
    (appendix_angular_weight_integrable ha hb _ _)

private theorem angular_average_scale_comparison {a b : ℝ} (ha : -1<a) (hb : -1<b)
    (j m r : ℕ) (hj : 0<j) (hm : 0<m) (hjm : j≤r*m) (hmj : m≤2*j)
    {D : ℝ} (hD : 0<D)
    (hDoubling : ∀ t v : ℝ, 0<v →
      (∫ u in t-2*v..t+2*v, appendixAngularWeight a b u)≤
        D*(∫ u in t-v..t+v, appendixAngularWeight a b u)) (t : ℝ) :
    ((r:ℝ)*D)⁻¹*appendixAngularAverage a b j t≤appendixAngularAverage a b m t ∧
      appendixAngularAverage a b m t≤ (2*D^r)*appendixAngularAverage a b j t := by
  let J := (j:ℝ)
  let M := (m:ℝ)
  let U := appendixAngularWeight a b
  let I (v : ℝ) := ∫ u in t-v..t+v, U u
  have hJ : 0<J := by dsimp only [J]; exact_mod_cast hj
  have hM : 0<M := by dsimp only [M]; exact_mod_cast hm
  have hjR : J≤(r:ℝ)*M := by dsimp only [J,M]; exact_mod_cast hjm
  have hmR : M≤2*J := by dsimp only [J,M]; exact_mod_cast hmj
  have hR : 0<(r:ℝ) := pos_of_mul_pos_left (hJ.trans_le hjR) hM.le
  have hI (v : ℝ) (hv : 0≤v) : 0≤I v :=
    intervalIntegral.integral_nonneg (by linarith only [hv]) (fun s _ => appendix_angular_weight_nonneg a b s)
  have hComparison₀ : I (1/J)≤D*I (1/M) := by
    have hρ : 0<1/(2*J) := by positivity
    have hW : 1/(2*J)≤1/M := div_le_div_of_nonneg_left zero_le_one hM hmR
    have hD' := hDoubling t (1/(2*J)) hρ
    rw [show 2*(1/(2*J))=1/J by field_simp [hJ.ne']] at hD'
    exact hD'.trans (mul_le_mul_of_nonneg_left (angular_window_mono ha hb t hρ.le hW) hD.le)
  have hComparison₁ : I (1/M)≤D^r*I (1/J) := by
    have hPower : (r:ℝ)≤(2:ℝ)^r := by exact_mod_cast (show r<2^r from Nat.lt_two_pow_self).le
    have hJpow : J≤(2:ℝ)^r*M := hjR.trans (mul_le_mul_of_nonneg_right hPower hM.le)
    have hW : 1/M≤(2:ℝ)^r*(1/J) := by
      apply (div_le_iff₀ hM).mpr
      have h : (1:ℝ)≤((2:ℝ)^r*M)/J := (le_div_iff₀ hJ).mpr (by simpa only [one_mul] using hJpow)
      exact h.trans_eq (by ring)
    exact (angular_window_mono ha hb t (by positivity) hW).trans
      (appendix_angular_window_dyadic hD hDoubling t (by positivity : 0<1/J) r)
  change ((r:ℝ)*D)⁻¹*(J*I (1/J))≤M*I (1/M) ∧
    M*I (1/M)≤(2*D^r)*(J*I (1/J))
  constructor
  · have h := mul_le_mul hjR hComparison₀ (hI _ (by positivity)) (by positivity)
    have hPos : 0<(r:ℝ)*D := mul_pos hR hD
    rw [←div_eq_inv_mul]
    apply (div_le_iff₀ hPos).mpr
    exact h.trans_eq (by ring)
  · calc
      _ ≤ M*(D^r*I (1/J)) := mul_le_mul_of_nonneg_left hComparison₁ hM.le
      _ ≤ (2*J)*(D^r*I (1/J)) := mul_le_mul_of_nonneg_right hmR
        (mul_nonneg (pow_nonneg hD.le _) (hI _ (by positivity)))
      _ = _ := by ring

/-- The averaged Jacobi weight has a positive cosine polynomial of the stated degree. -/
theorem appendix_angular_polynomial_majorant {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ j : ℕ, 2≤j →
      ∃ Q : ℝ[X], Q.natDegree≤j ∧ (∀ x∈Icc (-1:ℝ) 1, 0≤Q.eval x) ∧
        ∀ t : ℝ, c*appendixAngularAverage a b j t≤Q.eval (cos t) ∧
          Q.eval (cos t)≤C*appendixAngularAverage a b j t := by
  obtain ⟨D,hD,hDoubling⟩ := jacobi_weight_doubling ha hb
  obtain ⟨r,hr⟩ := exists_nat_gt (2*D)
  have hr₀ : 0<r := by exact_mod_cast (by linarith only [hr,hD] : 0<(r:ℝ))
  have hPow : D/(2:ℝ)^(2*r)≤1/2 := by
    have H : (r:ℝ)<(2:ℝ)^r := by exact_mod_cast (show r<2^r from Nat.lt_two_pow_self)
    have H' : (2:ℝ)^r≤(2:ℝ)^(2*r) := pow_le_pow_right₀ (by norm_num) (by omega)
    apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^(2*r))).mpr
    linarith only [hr,H,H']
  let c := ((2/π)^2)^r/((r:ℝ)*D)
  let C := (2*π^(2*r)*D)*(2*D^r)
  have hc : 0<c := by
    dsimp only [c]
    have hr' : 0<(r:ℝ) := by exact_mod_cast hr₀
    positivity
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨c,C,hc,hC,?_⟩
  intro j hj
  let m := j/r+1
  have hm : 0<m := Nat.succ_pos _
  have hJ : 0<j := by omega
  have hjm : j≤r*m := by
    have h := Nat.mod_lt j hr₀
    have h' := Nat.mod_add_div j r
    dsimp only [m]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hmj : m≤2*j := by
    have h := Nat.div_le_self j r
    dsimp only [m]
    omega
  have hDegree : (appendixFejerPowerPolynomial m r).natDegree≤j := by
    refine (appendix_fejer_power_degree m r).trans ?_
    dsimp only [m]
    rw [Nat.add_sub_cancel,Nat.mul_comm]
    exact Nat.div_mul_le_self j r
  obtain ⟨Q,hQ,hEval⟩ := appendix_angular_convolution_polynomial (appendix_angular_weight_even a b)
    (appendix_angular_weight_integrable ha hb (-π) π) (appendixFejerPowerPolynomial m r) hDegree
  have hRates (t : ℝ) : c*appendixAngularAverage a b j t≤Q.eval (cos t) ∧
      Q.eval (cos t)≤C*appendixAngularAverage a b j t := by
    rw [hEval,←appendix_angular_kernel_average_period]
    obtain ⟨hL,hU⟩ := angular_average_scale_comparison ha hb j m r hJ hm hjm hmj hD hDoubling t
    constructor
    · exact (show c*appendixAngularAverage a b j t=
        (((2/π)^2)^r)*(((r:ℝ)*D)⁻¹*appendixAngularAverage a b j t) by dsimp only [c]; ring).le.trans
        ((mul_le_mul_of_nonneg_left hL (by positivity)).trans (appendix_angular_kernel_average_lower ha hb m r hm t))
    · exact (appendix_angular_kernel_average_upper ha hb m r hm hD hDoubling hPow t).trans
        ((mul_le_mul_of_nonneg_left hU (by positivity)).trans_eq (by dsimp only [C]; ring))
  refine ⟨Q,hQ,?_,hRates⟩
  intro x hx
  rw [←cos_arccos hx.1 hx.2]
  have hz : 0≤appendixAngularAverage a b j (arccos x) := by
    unfold appendixAngularAverage
    exact mul_nonneg (Nat.cast_nonneg _) (intervalIntegral.integral_nonneg (by
      have h : 0≤1/(j:ℝ) := by positivity
      linarith only [h]) (fun s _ => appendix_angular_weight_nonneg a b s))
  exact (mul_nonneg hc.le hz).trans (hRates (arccos x)).1

end
end PersymmetricExtremals
