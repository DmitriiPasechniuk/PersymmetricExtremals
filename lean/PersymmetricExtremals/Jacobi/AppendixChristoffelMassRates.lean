import PersymmetricExtremals.Jacobi.AppendixChristoffelLocalRates

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The mass estimates (A.20) and the corresponding central product estimate for
the two minimizers. The size bound on the Christoffel value is the
hypothesis of the article's mass argument. -/
theorem appendix_christoffel_mass_rates {β : ℝ} (hβ : -1<β) {target : Bool}
    (hPolynomials : AppendixChristoffelPolynomialBounds hβ target) {L : ℝ} (hL : 0<L) :
    ∃ C₀>0, ∃ C>0, ∃ N₀≥(3:ℝ), ∀ n m : ℕ,
      N₀≤(n:ℝ)+1 → 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M := appendixChristoffelMeasure hβ n target
      let y := M.node 0
      let Λ := M.christoffelValue m y
      let R := M.christoffelMinimizer m y
      Λ≤L/(m:ℝ)^2 → ∀ i : Fin (n+1),
      ∀ x∈uIcc ((shiftedNodes hβ n).value i) ((articleNodes β hβ (n+1)).value i),
        let w := appendixPolynomialWeight hβ i
        let κ := (appendixPairEdgeIndex i:ℝ)
        let k := (i.val:ℝ)+1
        (i∉appendixChristoffelCentral hβ n →
          w*(R.eval x)^2≤C₀*Λ^2*m/N ∧ C₀*Λ^2*m/N≤C*Λ/(N*m) ∧
          w*|R.eval x*R.derivative.eval x|≤C₀*Λ^2*m*N/κ ∧
          C₀*Λ^2*m*N/κ≤C*Λ*N/(m*κ)) ∧
        (i∈appendixChristoffelCentral hβ n →
          w*(R.eval x)^2≤C*Λ*m/N ∧
          w*|R.eval x*R.derivative.eval x|≤C₀*Λ^2*(m:ℝ)^3*N/k ∧
          C₀*Λ^2*(m:ℝ)^3*N/k≤C*Λ*m*N/k) := by
  obtain ⟨B,hB,N₀,hN₀,hRates⟩ := appendix_christoffel_local_kernel_rates hβ hPolynomials
  let C₀ := B^2
  let C := C₀*L
  refine ⟨C₀,sq_pos_of_pos hB,C,mul_pos (sq_pos_of_pos hB) hL,N₀,hN₀,?_⟩
  intro n m hN₀' hm hmHalf N M y Λ R hΛUpper i x hx w κ k
  let K := M.christoffelPolynomial m y
  let s := sqrt (N*w)
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hN : 0<N := by unfold N; positivity
  have hw : 0<w := appendix_christoffel_weight_pos hβ i
  have hκ : 0<κ := by unfold κ; exact_mod_cast appendixPairEdgeIndex_pos i
  have hk : 0<k := by unfold k; positivity
  have hΛ : 0<Λ := inv_pos_of_pos (M.christoffelKernel_pos hm y)
  have hSize : Λ*(m:ℝ)^2≤L := (le_div_iff₀ (sq_pos_of_pos hmR)).mp hΛUpper
  have hC {a : ℝ} (ha : 0≤a) : C₀*(Λ*(m:ℝ)^2)*a≤C*a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSize (sq_nonneg B)) ha
  obtain ⟨hFar,hCentral⟩ := hRates n m hN₀' hm hmHalf i x hx
  constructor
  · intro hi
    obtain ⟨_,hValue,hDerivative⟩ := hFar hi
    have hDeriv : s*|K.derivative.eval x|≤(B*sqrt m)*(N^2/κ) := by
      convert hDerivative using 1
      ring
    obtain ⟨hMass,hProduct⟩ := M.christoffelMinimizer_mass_bounds hm hN hw.le
      (mul_nonneg hB.le (sqrt_nonneg (m:ℝ))) hValue hDeriv
    refine ⟨?_,?_,?_,?_⟩
    · apply hMass.trans_eq
      unfold C₀
      rw [mul_pow,sq_sqrt hmR.le]
      ring
    · calc
        _ = C₀*(Λ*(m:ℝ)^2)*(Λ/(N*m)) := by field_simp [hN.ne',hmR.ne']
        _ ≤ C*(Λ/(N*m)) := hC (by positivity)
        _ = _ := by ring
    · apply hProduct.trans_eq
      unfold C₀
      rw [mul_pow,sq_sqrt hmR.le]
      field_simp [hN.ne',hκ.ne']
      ring
    · calc
        _ = C₀*(Λ*(m:ℝ)^2)*(Λ*N/(m*κ)) := by field_simp [hmR.ne',hκ.ne']
        _ ≤ C*(Λ*N/(m*κ)) := hC (by positivity)
        _ = _ := by ring
  · intro hi
    obtain ⟨_,hValue,hDerivative⟩ := hCentral hi
    have hDeriv : s*|K.derivative.eval x|≤(B*m*sqrt m)*(N^2/k) := by
      convert hDerivative using 1
      ring
    obtain ⟨hMass,hProduct⟩ := M.christoffelMinimizer_mass_bounds hm hN hw.le
      (by positivity : 0≤B*m*sqrt (m:ℝ)) hValue hDeriv
    have hA : (B*(m:ℝ)*sqrt m)^2=C₀*(m:ℝ)^3 := by
      unfold C₀
      rw [mul_pow (B*(m:ℝ)),sq_sqrt hmR.le]
      ring
    refine ⟨?_,?_,?_⟩
    · calc
        _ ≤ Λ^2*(B*(m:ℝ)*sqrt m)^2/N := hMass
        _ = C₀*(Λ*(m:ℝ)^2)*(Λ*m/N) := by rw [hA]; ring
        _ ≤ C*(Λ*m/N) := hC (by positivity)
        _ = _ := by ring
    · apply hProduct.trans_eq
      rw [hA]
      field_simp [hN.ne',hk.ne']
      ring
    · calc
        _ = C₀*(Λ*(m:ℝ)^2)*(Λ*m*N/k) := by ring
        _ ≤ C*(Λ*m*N/k) := hC (by positivity)
        _ = _ := by ring

/-- The mean-value step for the squared minimizer, with its weight held fixed. -/
theorem appendix_weighted_square_shift {P : ℝ[X]} {a b w A : ℝ} (hw : 0≤w)
    (hA : ∀ x∈uIcc a b, w*|P.eval x*P.derivative.eval x|≤A) :
    w*|P.eval b^2-P.eval a^2|≤2*A*|b-a| := by
  let f (x : ℝ) := w*(P.eval x)^2
  let d (x : ℝ) := 2*w*(P.eval x*P.derivative.eval x)
  have hD (x : ℝ) (_ : x∈uIcc a b) : HasDerivWithinAt f (d x) (uIcc a b) x := by
    have hd := (((P.hasDerivAt x).pow 2).const_mul w).hasDerivWithinAt (s := uIcc a b)
    have hEq : d x=w*((2:ℝ)*P.eval x^(2-1:ℕ)*P.derivative.eval x) := by
      simp only [d,show (2-1:ℕ)=1 by norm_num,pow_one]
      ring
    rw [hEq]
    exact hd
  have hB (x : ℝ) (hx : x∈uIcc a b) : ‖d x‖≤2*A := by
    change ‖2*w*(P.eval x*P.derivative.eval x)‖≤2*A
    rw [Real.norm_eq_abs,abs_mul (2*w),abs_of_nonneg (by positivity : 0≤2*w),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA x hx) (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
    (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,show f b-f a=w*(P.eval b^2-P.eval a^2) by unfold f; ring,
    abs_mul,abs_of_nonneg hw] at h
  exact h

/-- The central-node mean-value estimate from A.6, for each of the
minimizers and each node segment. -/
theorem appendix_christoffel_square_shift {β : ℝ} (hβ : -1<β) (n m : ℕ) (target : Bool)
    (i : Fin (n+1)) {A : ℝ} :
    let M := appendixChristoffelMeasure hβ n target
    let R := M.christoffelMinimizer m (M.node 0)
    let z₀ := (shiftedNodes hβ n).value i
    let z := (articleNodes β hβ (n+1)).value i
    (∀ x∈uIcc z₀ z, |R.eval x*R.derivative.eval x|≤A) →
      |R.eval z^2-R.eval z₀^2|≤2*|z-z₀| *A := by
  intro M R z₀ z hR
  have h := appendix_weighted_square_shift (P := R) (w := 1) (by norm_num)
    (fun x hx => by simpa only [one_mul] using hR x hx)
  calc
    _ ≤ 2*A*|z-z₀| := by simpa only [one_mul] using h
    _ = _ := by ring

/-- The maximum in the central mean-value step is attained on the node segment. -/
theorem appendix_christoffel_square_shift_max {β : ℝ} (hβ : -1<β) (n m : ℕ) (target : Bool)
    (i : Fin (n+1)) :
    let M := appendixChristoffelMeasure hβ n target
    let R := M.christoffelMinimizer m (M.node 0)
    let z₀ := (shiftedNodes hβ n).value i
    let z := (articleNodes β hβ (n+1)).value i
    ∃ t∈uIcc z₀ z, (∀ x∈uIcc z₀ z, |R.eval x*R.derivative.eval x|≤|R.eval t*R.derivative.eval t|) ∧
      |R.eval z^2-R.eval z₀^2|≤2*|z-z₀| * |R.eval t*R.derivative.eval t| := by
  intro M R z₀ z
  let f (x : ℝ) := |R.eval x*R.derivative.eval x|
  have hc : Continuous f := (R.continuous.mul R.derivative.continuous).abs
  obtain ⟨t,ht,hMax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hc.continuousOn
    (s := uIcc z₀ z)
  exact ⟨t,ht,isMaxOn_iff.mp hMax,appendix_christoffel_square_shift hβ n m target i (isMaxOn_iff.mp hMax)⟩

end
end PersymmetricExtremals
