import PersymmetricExtremals.Finite.ChristoffelTaylor

namespace PersymmetricExtremals.Finite.DiscreteMeasure

open Real Polynomial Set
noncomputable section

/-- The CD Taylor bound at the scale used in the two directions of A.14. -/
theorem christoffel_taylor_small_cutoff {n : ℕ} (M : DiscreteMeasure (n+1)) {m : ℕ}
    (hm : 0<m) (hmN : m≤n) (y : ℝ) (hy : y≤1) (hNodes : ∀ i, M.node i≤1)
    {D A U L : ℝ} (hD : 0<D) (hA : 0<A) (hU : 0<U) (_hL : 0<L)
    (H : ℝ → ℝ) (hH : ContDiff ℝ 2 H)
    (hFirst : |deriv H y|≤D/((n:ℝ)+1))
    (hSecond : ∀ x<1, |deriv (deriv H) x|≤D/((n:ℝ)+1))
    (hCoupling : recurrenceLink M.reconstructed m≤A)
    (hTop : ((normalizedLeading M.reconstructed m).eval y)^2≤U*(m:ℝ))
    (hTop' : ((normalizedLeading M.reconstructed (m-1)).eval y)^2≤U*(m:ℝ))
    (hValue : M.christoffelValue m y≤L/(m:ℝ)^2) :
    let N := (n:ℝ)+1
    let R := M.christoffelMinimizer m y
    let Λ := M.christoffelValue m y
    |(∑ k, M.weight k*H (M.node k)*(R.eval (M.node k))^2)-H y*Λ|≤
      (A*D*U*(1+A)*L)*Λ/(N*(m:ℝ)) := by
  let N := (n:ℝ)+1
  let p := (normalizedLeading M.reconstructed m).eval y
  let q := (normalizedLeading M.reconstructed (m-1)).eval y
  let B := D/N
  let a := recurrenceLink M.reconstructed m
  let Λ := M.christoffelValue m y
  have hNm : 0<N := by dsimp only [N]; positivity
  have hm₀ : (0:ℝ)<m := by exact_mod_cast hm
  have hB : 0<B := div_pos hD hNm
  have ha : 0≤a := by
    have he : m-1<n := by omega
    have H := recurrenceLink_pos M.reconstructed_irreducible he
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hm)] at H
    exact H.le
  have hΛ : 0<Λ := inv_pos_of_pos (M.christoffelKernel_pos hm y)
  have hY₀ : UniqueDiffWithinAt ℝ (Iic 1) y := uniqueDiffOn_Iic 1 y hy
  have hY : derivWithin H (Iic 1) y=deriv H y :=
    ((hH.differentiable (by norm_num) y).hasDerivAt.hasDerivWithinAt).derivWithin hY₀
  have hSecond' (x : ℝ) (hx : x<1) : |iteratedDeriv 2 H x|≤B := by
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    exact hSecond x hx
  have h0 := M.christoffel_taylor_bound hm hmN y hy hNodes H hH.contDiffOn B hSecond'
  rw [hY] at h0
  change _≤Λ^2*a*(|deriv H y*p*q|+(B/2)*a*(p^2+q^2)) at h0
  have hTopSum : p^2+q^2≤2*U*(m:ℝ) := by nlinarith only [hTop,hTop']
  have hpq : |p| * |q|≤U*(m:ℝ) := by
    have H := sq_nonneg (|p|-|q|)
    have H' : (|p|-|q|)^2=p^2+q^2-2*(|p| * |q|) := by rw [sub_sq,sq_abs,sq_abs]; ring
    rw [H'] at H
    linarith only [H,hTopSum]
  have hFirst' : |deriv H y*p*q|≤B*(U*(m:ℝ)) := by
    rw [abs_mul,abs_mul,mul_assoc]
    exact mul_le_mul hFirst hpq (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB.le
  have hSecond'' : (B/2)*a*(p^2+q^2)≤A*(B*(U*(m:ℝ))) := by
    have H := mul_le_mul (mul_le_mul_of_nonneg_left hCoupling (by positivity : 0≤B/2))
      hTopSum (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity : 0≤B/2*A)
    exact H.trans_eq (by ring)
  have hRate : Λ^2*(m:ℝ)/N≤L*Λ/(N*(m:ℝ)) := by
    have H := (le_div_iff₀ (sq_pos_of_pos hm₀)).mp hValue
    have H' := mul_le_mul_of_nonneg_left H hΛ.le
    apply (le_div_iff₀ (mul_pos hNm hm₀)).mpr
    exact (show (Λ^2*(m:ℝ)/N)*(N*(m:ℝ))=Λ*(Λ*(m:ℝ)^2) by field_simp [hNm.ne']).le.trans
      (H'.trans_eq (by ring))
  refine h0.trans ?_
  calc
    _ ≤ (Λ^2*A)*(B*(U*(m:ℝ))+A*(B*(U*(m:ℝ)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hCoupling (sq_nonneg _))
        (add_le_add hFirst' hSecond'') (add_nonneg (abs_nonneg _) (by positivity)) (by positivity)
    _ = (A*D*U*(1+A))*(Λ^2*(m:ℝ)/N) := by dsimp only [B]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hRate (by positivity)).trans_eq (by ring)

end
end PersymmetricExtremals.Finite.DiscreteMeasure
