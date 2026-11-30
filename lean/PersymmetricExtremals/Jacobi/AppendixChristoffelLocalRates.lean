import PersymmetricExtremals.Finite.ChristoffelKernelRates
import PersymmetricExtremals.Jacobi.AppendixChristoffelCouplingBounds
import PersymmetricExtremals.Jacobi.AppendixChristoffelGeometry

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The two finite measures of A.6, with the Boolean choosing the target. -/
def appendixChristoffelMeasure {β : ℝ} (hβ : -1<β) (n : ℕ) (target : Bool) :
    DiscreteMeasure (n+1) :=
  if target then appendixTargetMeasure hβ n else shiftedModelMeasure hβ n

/-- The input polynomial bounds use the normalized polynomials of the selected finite problem. -/
def AppendixChristoffelPolynomialBounds {β : ℝ} (hβ : -1<β) (target : Bool) : Prop :=
  ∃ B>0, ∀ n : ℕ, ∀ j : Fin (n+1), (j.val:ℝ)≤((n:ℝ)+1)/2+1 →
    let M := appendixChristoffelMeasure hβ n target
    let p := normalizedLeading M.reconstructed j.val
    |p.eval (M.node 0)|≤B*sqrt ((j.val:ℝ)+1) ∧
    ∀ i : Fin (n+1), ∀ x∈uIcc ((shiftedNodes hβ n).value i) ((articleNodes β hβ (n+1)).value i),
      let N := (n:ℝ)+1
      let s := sqrt (N*appendixPolynomialWeight hβ i)
      s*|p.eval x|≤B ∧ s*|p.derivative.eval x|≤B*N^2/(appendixPairEdgeIndex i:ℝ)

/-- The target instance of the local polynomial estimates is supplied by A.12. -/
abbrev AppendixCanonicalChristoffelBounds {β : ℝ} (hβ : -1<β) : Prop :=
  AppendixChristoffelPolynomialBounds hβ true

theorem appendix_christoffel_weight_pos {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1)) :
    0<appendixPolynomialWeight hβ i :=
  (Finite.spectralWeights _ (betaModelFiber hβ n)).property.1 i

/-- The shifted model satisfies the local estimates without A.12. -/
theorem appendix_model_christoffel_polynomial_bounds {β : ℝ} (hβ : -1<β) :
    AppendixChristoffelPolynomialBounds hβ false := by
  obtain ⟨B,hB,hModel⟩ := appendix_polynomial_segment_bounds hβ
  obtain ⟨c,C,hc,hC,hTop⟩ := appendix_model_top_growth hβ
  let S := max B (sqrt C)
  have hBS : B≤S := le_max_left _ _
  have hCS : sqrt C≤S := le_max_right _ _
  refine ⟨S,hB.trans_le hBS,?_⟩
  intro n j hj M p
  let p₀ := shiftedModelPolynomial hβ n j
  have hp : p=p₀ := normalizedLeading_eq_orthogonalPolynomial (shiftedModelMeasure hβ n) j
  change |p.eval ((shiftedNodes hβ n).value 0)|≤_ ∧ _
  rw [hp]
  have hSquared : (p₀.eval ((shiftedNodes hβ n).value 0))^2≤C*((j.val:ℝ)+1) :=
    (hTop n j hj).2.1
  have hRoot : |p₀.eval ((shiftedNodes hβ n).value 0)|≤sqrt C*sqrt ((j.val:ℝ)+1) := by
    have h := sqrt_le_sqrt hSquared
    simpa only [sqrt_sq_eq_abs,sqrt_mul hC.le] using h
  refine ⟨hRoot.trans (mul_le_mul_of_nonneg_right hCS (sqrt_nonneg _)),?_⟩
  intro i x hx N s
  obtain ⟨hValue,hDerivative⟩ := hModel n j hj i x hx
  refine ⟨hValue.trans hBS,hDerivative.trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBS (sq_nonneg _)) (Nat.cast_nonneg _)

theorem appendix_christoffel_polynomial_bounds {β : ℝ} (hβ : -1<β) {target : Bool}
    (hPolynomials : AppendixChristoffelPolynomialBounds hβ target) :
    ∃ B≥(1:ℝ), ∀ n m : ℕ, 0<m → m≤n → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let M := appendixChristoffelMeasure hβ n target
      let y := M.node 0
      recurrenceLink M.reconstructed m≤B ∧
      ∀ i : Fin (n+1), ∀ x∈uIcc ((shiftedNodes hβ n).value i) ((articleNodes β hβ (n+1)).value i),
        let N := (n:ℝ)+1
        let s := sqrt (N*appendixPolynomialWeight hβ i)
        let d := N^2/(appendixPairEdgeIndex i:ℝ)
        ∀ j≤m, let p := normalizedLeading M.reconstructed j
          s*|p.eval x|≤B ∧ s*|p.derivative.eval x|≤B*d ∧ |p.eval y|≤2*B*sqrt m := by
  obtain ⟨A,hA,hPolynomials⟩ := hPolynomials
  obtain ⟨L,hL,hCoupling⟩ := appendix_christoffel_couplings hβ
  let S := max 1 (max A L)
  have hS : 1≤S := le_max_left _ _
  have hAS : A≤S := (le_max_left _ _).trans (le_max_right _ _)
  have hLS : L≤S := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨S,hS,?_⟩
  intro n m hm hmN hmHalf
  let M := appendixChristoffelMeasure hβ n target
  let y := M.node 0
  have hLink : recurrenceLink M.reconstructed m≤S := by
    obtain ⟨hT,hM,hNorm⟩ := hCoupling n m hm hmN
    cases target
    · exact hM.trans (hNorm.trans hLS)
    · exact hT.trans hS
  refine ⟨hLink,?_⟩
  intro i x hx N s d j hj
  let v : Fin (n+1) := ⟨j,lt_of_le_of_lt (hj.trans hmN) (Nat.lt_succ_self n)⟩
  have hv : (v.val:ℝ)≤(m:ℝ) := by unfold v; exact_mod_cast hj
  have hvHalf := hv.trans hmHalf
  have hm₁ : (1:ℝ)≤m := by exact_mod_cast hm
  have hd : 0≤d := by unfold d N; positivity
  have hS₀ : 0≤S := zero_le_one.trans hS
  have hsqrt : sqrt ((v.val:ℝ)+1)≤2*sqrt m := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (Nat.cast_nonneg m)]
    nlinarith only [hv,hm₁]
  have hGrow {R : ℝ} (hR : 0≤R) (hRS : R≤S) :
      R*sqrt ((v.val:ℝ)+1)≤2*S*sqrt m := by
    calc
      _ ≤ S*(2*sqrt m) := mul_le_mul hRS hsqrt (sqrt_nonneg _) hS₀
      _ = _ := by ring
  obtain ⟨hU,hT⟩ := hPolynomials n v hvHalf
  obtain ⟨hValue,hDerivative⟩ := hT i x hx
  refine ⟨hValue.trans hAS,?_,hU.trans (hGrow hA.le hAS)⟩
  exact (show _≤A*d from hDerivative.trans_eq (by unfold d; ring)).trans
    (mul_le_mul_of_nonneg_right hAS hd)

/-- The separated and termwise estimates on the node segments.
The common upper bound on the supported polynomial degrees keeps the
Christoffel–Darboux numerator within the finite orthonormal family. -/
theorem appendix_christoffel_local_kernel_rates {β : ℝ} (hβ : -1<β) {target : Bool}
    (hPolynomials : AppendixChristoffelPolynomialBounds hβ target) :
    ∃ C>0, ∃ N₀≥(3:ℝ), ∀ n m : ℕ, N₀≤(n:ℝ)+1 → 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      ∀ i : Fin (n+1),
      ∀ x∈uIcc ((shiftedNodes hβ n).value i) ((articleNodes β hβ (n+1)).value i),
        let N := (n:ℝ)+1
        let M := appendixChristoffelMeasure hβ n target
        let y := M.node 0
        let s := sqrt (N*appendixPolynomialWeight hβ i)
        let κ := (appendixPairEdgeIndex i:ℝ)
        let K := M.christoffelPolynomial m y
        (i∉appendixChristoffelCentral hβ n →
          (1/3:ℝ)≤|x-y| ∧ s*|K.eval x|≤C*sqrt m ∧
            s*|K.derivative.eval x|≤C*sqrt m*N^2/κ) ∧
        (i∈appendixChristoffelCentral hβ n →
          appendixPairEdgeIndex i=i.val+1 ∧ s*|K.eval x|≤C*m*sqrt m ∧
            s*|K.derivative.eval x|≤C*m*sqrt m*N^2/((i.val:ℝ)+1)) := by
  obtain ⟨B,hB,hInput⟩ := appendix_christoffel_polynomial_bounds hβ hPolynomials
  obtain ⟨N₀,hN₀,hGeom⟩ := appendix_christoffel_geometry hβ
  let C := 48*B^3
  have hB₀ : 0≤B := zero_le_one.trans hB
  have hC : 0<C := by unfold C; exact mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le hB) 3)
  refine ⟨C,hC,N₀,hN₀,?_⟩
  intro n m hN hm hmHalf i x hx N M y s κ K
  have hNS : 3≤N := hN₀.trans hN
  have hmN : m≤n := by
    have hr : (m:ℝ)<(n:ℝ)+1 := by linarith only [hmHalf,hNS]
    have hs : m<n+1 := by exact_mod_cast hr
    exact Nat.le_of_lt_succ hs
  have hN₁ : 1≤N := (by norm_num : (1:ℝ)≤3).trans hNS
  have hk : 0<κ := by unfold κ; exact_mod_cast appendixPairEdgeIndex_pos i
  have hkN : κ≤N := by
    unfold κ N
    exact_mod_cast appendixPairEdgeIndex_le_size i
  have hd : 1≤N^2/κ := (le_div_iff₀ hk).2 (by
    nlinarith only [hkN,mul_nonneg (zero_le_one.trans hN₁) (sub_nonneg.mpr hN₁)])
  have hs : 0≤s := sqrt_nonneg _
  have hP := hInput n m hm hmN hmHalf
  have hA := (hGeom n hN).2
  have hSquare : 2*B^2≤C := by
    unfold C
    nlinarith only [sq_nonneg B,mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hB)]
  constructor
  · intro hi
    have hsep : (1/3:ℝ)≤|x-y| := by
      obtain ⟨h₀,h₁⟩ := hA.2 i hi x hx
      cases target
      · exact h₀
      · exact h₁
    have h := M.christoffel_darboux_scaled_bounds hmN hs hB₀
      (mul_nonneg (by positivity) (sqrt_nonneg (m:ℝ))) hd hsep hP.1
      (fun j hj => hP.2 i x hx j (by
        rcases Finset.mem_insert.mp hj with h | h
        · rw [h]; omega
        · have h' := Finset.mem_singleton.mp h; omega))
    have hK : s*|K.eval x|≤C*sqrt m := by
      apply h.1.trans
      unfold C
      nlinarith only [mul_nonneg (pow_nonneg hB₀ 3) (sqrt_nonneg (m:ℝ))]
    refine ⟨hsep,hK,h.2.trans_eq ?_⟩
    unfold C
    ring
  · intro hi
    have hIndex := hA.1 i hi
    have h := M.christoffel_termwise_scaled_bounds m (y := y) hs hB₀ (by positivity : 0≤N^2/κ)
      (fun j hj => hP.2 i x hx j hj.le)
    have hM : (0:ℝ)≤m := Nat.cast_nonneg _
    have hR : 0≤sqrt (m:ℝ) := sqrt_nonneg _
    have hBound : (2*B^2)*m*sqrt m≤C*m*sqrt m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSquare hM) hR
    refine ⟨hIndex,?_,?_⟩
    · exact h.1.trans ((show (m:ℝ)*B*(2*B*sqrt m)=(2*B^2)*m*sqrt m by ring).le.trans hBound)
    · have hκ : κ=(i.val:ℝ)+1 := by unfold κ; rw [hIndex,Nat.cast_succ]
      rw [←hκ]
      calc
        _ ≤ (m:ℝ)*B*(2*B*sqrt m)*(N^2/κ) := h.2
        _ = ((2*B^2)*m*sqrt m)*(N^2/κ) := by ring
        _ ≤ (C*m*sqrt m)*(N^2/κ) := mul_le_mul_of_nonneg_right hBound (by positivity)
        _ = _ := by ring

end
end PersymmetricExtremals
