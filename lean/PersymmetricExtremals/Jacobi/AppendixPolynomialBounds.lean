import PersymmetricExtremals.Jacobi.AppendixModelPolynomialWeight
import PersymmetricExtremals.Finite.CosineScaledPolynomialBounds
import PersymmetricExtremals.Finite.CosineAffinePolynomials

namespace PersymmetricExtremals

open Real Set Polynomial Finite.CosineModel
noncomputable section

def appendixOtherExponent (β : ℝ) {n : ℕ} (i : Fin (n+1)) : ℝ :=
  if appendixNearHalf i then betaRight β else 1/2

/-- The endpoints use a fixed spectral disc budget; all larger indices admit a comparable angle. -/
theorem appendix_polynomial_evaluation_cases {β : ℝ} (hβ : -1<β) :
    ∃ B T a : ℝ, 0<B ∧ 0<T ∧ 0<a ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      ∀ x∈uIcc ((shiftedNodes hβ n).value i) ((articleNodes β hβ (n+1)).value i),
      let N := (n:ℝ)+1
      let κ := (appendixPairEdgeIndex i:ℝ)
      let y := appendixOrientedValue β i x
      let γ := appendixOrientedExponent β i
      let d := appendixOtherExponent β i
      (κ≤T ∧ |y-topNode n γ d| * N^2≤B) ∨
      ∃ θ∈Icc (0:ℝ) (3*π/4), cos θ=y ∧ a*(κ/N)≤θ := by
  obtain ⟨A,hA,hNear⟩ := appendix_oriented_near_model hβ
  obtain ⟨c,C,hc,hC,hAngle⟩ := appendix_oriented_angle_scale hβ
  let q := (2/(3*π))^2/16
  let T := max (|β|+4) (max (1:ℝ) (A/(q*c^2)))
  let G := max (1/2) (betaRight β)
  let H := G*π/min (1:ℝ) (1/2+betaRight β)
  let B := A+(C*T)^2/2+H^2/2
  have hT₁ : 1≤T := (le_max_left _ _).trans (le_max_right _ _)
  have hT : 0<T := zero_lt_one.trans_le hT₁
  have hG : 0<G := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)
  have hdβ : 0<betaRight β := betaRight_pos hβ
  have hH : 0<H := by dsimp only [H]; positivity
  have hq : 0<q := by dsimp only [q]; positivity
  refine ⟨B,T,c/2,by dsimp only [B]; positivity,hT,by positivity,?_⟩
  intro n i x hx
  let N := (n:ℝ)+1
  let κ := (appendixPairEdgeIndex i:ℝ)
  let y := appendixOrientedValue β i x
  let φ := appendixOrientedAngle β i
  let γ := appendixOrientedExponent β i
  let d := appendixOtherExponent β i
  let e := γ*step n γ d
  have hN : 0<N := by dsimp only [N]; positivity
  have hκ : 0<κ := by dsimp only [κ]; exact_mod_cast appendixPairEdgeIndex_pos i
  have hκ₁ : 1≤κ := by dsimp only [κ]; exact_mod_cast Nat.succ_le_of_lt (appendixPairEdgeIndex_pos i)
  have hκN : κ≤N := by dsimp only [κ,N]; exact_mod_cast appendixPairEdgeIndex_le_size i
  have hγd : 0<γ ∧ 0<d ∧ γ≤G ∧ γ+d=1/2+betaRight β := by
    dsimp only [γ,d,appendixOrientedExponent,appendixOtherExponent]
    split_ifs
    · exact ⟨by norm_num,hdβ,le_max_left _ _,rfl⟩
    · exact ⟨hdβ,by norm_num,le_max_right _ _,add_comm _ _⟩
  obtain ⟨hγ,hd,hγG,hSigma⟩ := hγd
  have he : 0<e := mul_pos hγ (step_pos hγ hd)
  have heN : e*N≤H := by
    have hs := cosine_envelope_step_mul hγ hd (n := n) (m := n) le_rfl
    change N*step n γ d≤π/min (1:ℝ) (γ+d) at hs
    rw [hSigma] at hs
    calc
      _ = γ*(N*step n γ d) := by dsimp only [e]; ring
      _ ≤ G*(π/min (1:ℝ) (1/2+betaRight β)) :=
        mul_le_mul hγG hs (mul_nonneg hN.le (step_pos hγ hd).le) hG.le
      _ = _ := by dsimp only [H]; rw [mul_div_assoc]
  have hNear' : |y-cos φ|≤A/(N^2*κ) := hNear n i x hx
  obtain ⟨hAngleLo,hAngleUp⟩ := hAngle n i
  have hφ : 0<φ := (mul_pos hc (div_pos hκ hN)).trans_le hAngleLo
  change (κ≤T ∧ |y-topNode n γ d| * N^2≤B) ∨
    ∃ θ∈Icc (0:ℝ) (3*π/4), cos θ=y ∧ (c/2)*(κ/N)≤θ
  by_cases hCut : κ≤T
  · left
    refine ⟨hCut,?_⟩
    have hφNT : φ*N≤C*T := by
      apply le_trans (mul_le_mul_of_nonneg_right hAngleUp hN.le)
      change (C*(κ/N))*N≤C*T
      rw [show (C*(κ/N))*N=C*κ by field_simp [hN.ne']]
      exact mul_le_mul_of_nonneg_left hCut hC.le
    have hNearN : |y-cos φ| *N^2≤A := by
      calc
        _ ≤ (A/(N^2*κ))*N^2 := mul_le_mul_of_nonneg_right hNear' (sq_nonneg _)
        _ = A/κ := by field_simp [hN.ne',hκ.ne']
        _ ≤ A := div_le_self hA.le hκ₁
    have hCos₁ : |cos φ-1|≤φ^2/2 := by
      simpa only [cos_zero,sin_zero,zero_mul,sub_zero] using appendix_cos_taylor_bound 0 φ
    have hCos₂ : |cos e-1|≤e^2/2 := by
      simpa only [cos_zero,sin_zero,zero_mul,sub_zero] using appendix_cos_taylor_bound 0 e
    have hTriangle : |y-topNode n γ d|≤ (|y-cos φ|+|cos φ-1|)+|cos e-1| := by
      change |y-cos e|≤_
      rw [show y-cos e=((y-cos φ)+(cos φ-1))-(cos e-1) by ring]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    calc
      _ ≤ ((|y-cos φ|+|cos φ-1|)+|cos e-1|)*N^2 :=
        mul_le_mul_of_nonneg_right hTriangle (sq_nonneg _)
      _ ≤ A+(φ*N)^2/2+(e*N)^2/2 := by
        have H₁ := mul_le_mul_of_nonneg_right hCos₁ (sq_nonneg N)
        have H₂ := mul_le_mul_of_nonneg_right hCos₂ (sq_nonneg N)
        nlinarith only [hNearN,H₁,H₂]
      _ ≤ _ := add_le_add
        (add_le_add le_rfl (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hφNT 2)
          (by norm_num)))
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) heN 2) (by norm_num))
  · right
    have hTk : T≤κ := le_of_not_ge hCut
    have hCutN : |β|+4≤N := (le_max_left _ _).trans (hTk.trans hκN)
    have hφMax : φ≤2*π/3 := appendix_oriented_angle_upper hβ i hCutN
    have hAκ : A≤(q*c^2)*κ := by
      have H : A/(q*c^2)≤T := (le_max_right _ _).trans (le_max_right _ _)
      rw [mul_comm]
      exact (div_le_iff₀ (mul_pos hq (sq_pos_of_pos hc))).mp (H.trans hTk)
    have hKCube : κ≤κ^3 := by
      have H : 1≤κ^2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hκ₁ 2
      exact (le_mul_of_one_le_right hκ.le H).trans_eq (by ring)
    have hNearSmall : |y-cos φ|≤q*φ^2 := by
      refine hNear'.trans ?_
      calc
        _ ≤ q*(c*(κ/N))^2 := by
          apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hN) hκ)).mpr
          calc
            _ ≤ (q*c^2)*κ^3 := hAκ.trans (mul_le_mul_of_nonneg_left hKCube (by positivity))
            _ = _ := by field_simp [hN.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hAngleLo 2) hq.le
    obtain ⟨θ,hθ,hCos,hScale,_⟩ := cosine_interior_angle_of_near hφ hφMax hNearSmall
    refine ⟨θ,hθ,hCos,?_⟩
    calc
      _ = (c*(κ/N))/2 := by ring
      _ ≤ φ/2 := div_le_div_of_nonneg_right hAngleLo (by norm_num)
      _ ≤ _ := hScale

/-- The simultaneous bounds (A.17) on every Jacobi/comparison segment. -/
theorem appendix_polynomial_segment_bounds {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ m : Fin (n+1), (m.val:ℝ)≤((n:ℝ)+1)/2+1 →
      ∀ i : Fin (n+1),
      ∀ x∈uIcc ((shiftedNodes hβ n).value i) ((articleNodes β hβ (n+1)).value i),
      let N := (n:ℝ)+1
      let w := appendixPolynomialWeight hβ i
      let P := shiftedModelPolynomial hβ n m
      sqrt (N*w)*|P.eval x|≤C ∧
        sqrt (N*w)*|P.derivative.eval x|≤C*N^2/(appendixPairEdgeIndex i:ℝ) := by
  have hHalf : (0:ℝ)<1/2 := by norm_num
  have hDβ := betaRight_pos hβ
  obtain ⟨B,T,a,hB,hT,ha,hCase⟩ := appendix_polynomial_evaluation_cases hβ
  obtain ⟨L,hL,hLeft⟩ := cosine_model_scaled_polynomial_bounds hHalf hDβ B (T := T) ha
  obtain ⟨R,hR,hRight⟩ := cosine_model_scaled_polynomial_bounds hDβ hHalf B (T := T) ha
  obtain ⟨_,W,_,hW,hWeight⟩ := appendix_polynomial_weight_profile hβ
  let D := max L R
  let C := (9/8)*(W*D)
  have hD : 0<D := hL.trans_le (le_max_left _ _)
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro n m hm i x hx
  let N := (n:ℝ)+1
  let κ := (appendixPairEdgeIndex i:ℝ)
  let t := κ/N
  let c := 1-epsilon β n
  let z := appendixUnshiftValue β n x
  let y := appendixOrientedValue β i x
  let P := modelPolynomial n (1/2) (betaRight β) hHalf hDβ m
  let U := shiftedModelPolynomial hβ n m
  let S := sqrt (N*appendixPolynomialWeight hβ i)
  let γ := appendixOrientedExponent β i
  let d := appendixOtherExponent β i
  have hN : 0<N := by dsimp only [N]; positivity
  have hκ : 0<κ := by dsimp only [κ]; exact_mod_cast appendixPairEdgeIndex_pos i
  have ht : 0<t := div_pos hκ hN
  have hc₀ : (8/9:ℝ)≤c := appendix_affine_scale_lower hβ n
  have hc : 0<c := (by norm_num : (0:ℝ)<8/9).trans_le hc₀
  have hcInv : 1/c≤9/8 := by
    apply (div_le_iff₀ hc).mpr
    nlinarith only [hc₀]
  have hEval : U.eval x=P.eval z := shiftedModelPolynomial_eval hβ m x
  have hEvalDeriv : |U.derivative.eval x|=|P.derivative.eval z|/c := by
    rw [show U.derivative.eval x=P.derivative.eval z/c from
      shiftedModelPolynomial_derivative_eval hβ m x,abs_div,abs_of_pos hc]
  have hGeometry := hCase n i x hx
  change (κ≤T ∧ |y-topNode n γ d| * N^2≤B) ∨
    ∃ θ∈Icc (0:ℝ) (3*π/4), cos θ=y ∧ a*t≤θ at hGeometry
  have hLocal : t^γ*|P.eval z|≤D ∧ t^γ*|P.derivative.eval z|≤D*N^2/κ := by
    by_cases hi : appendixNearHalf i
    · have hγ : γ=1/2 := ite_eq_left hi
      have hd : d=betaRight β := ite_eq_left hi
      have hy : y=z := ite_eq_left hi
      rw [hγ,hd,hy] at hGeometry
      obtain ⟨hV,hD₀⟩ := hLeft n m hm z κ hκ hGeometry
      rw [hγ]
      exact ⟨hV.trans (le_max_left _ _),hD₀.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hκ.le)⟩
    · have hγ : γ=betaRight β := ite_eq_right hi
      have hd : d=1/2 := ite_eq_right hi
      have hy : y= -z := ite_eq_right hi
      rw [hγ,hd,hy] at hGeometry
      obtain ⟨hV,hD₀⟩ := hRight n m hm (-z) κ hκ hGeometry
      obtain ⟨hP,hDP⟩ := cosine_model_reflection_abs hHalf hDβ m z
      change |P.eval z|= _ at hP
      change |P.derivative.eval z|= _ at hDP
      rw [hγ,hP,hDP]
      exact ⟨hV.trans (le_max_right _ _),hD₀.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hκ.le)⟩
  have hS : S≤W*t^γ := (hWeight n i).2
  have hValue : S*|P.eval z|≤W*D := by
    calc
      _ ≤ (W*t^γ)*|P.eval z| := mul_le_mul_of_nonneg_right hS (abs_nonneg _)
      _ = W*(t^γ*|P.eval z|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLocal.1 hW.le
  have hDeri : S*|P.derivative.eval z|≤W*D*N^2/κ := by
    calc
      _ ≤ (W*t^γ)*|P.derivative.eval z| := mul_le_mul_of_nonneg_right hS (abs_nonneg _)
      _ = W*(t^γ*|P.derivative.eval z|) := by ring
      _ ≤ W*(D*N^2/κ) := mul_le_mul_of_nonneg_left hLocal.2 hW.le
      _ = _ := by ring
  change S*|U.eval x|≤C ∧ S*|U.derivative.eval x|≤C*N^2/κ
  rw [hEval,hEvalDeriv]
  refine ⟨hValue.trans ?_,?_⟩
  · exact le_mul_of_one_le_left (mul_nonneg hW.le hD.le) (by norm_num)
  · calc
      _ = (S*|P.derivative.eval z|)/c := by ring
      _ ≤ (W*D*N^2/κ)/c := div_le_div_of_nonneg_right hDeri hc.le
      _ = (W*D*N^2/κ)*(1/c) := by ring
      _ ≤ (W*D*N^2/κ)*(9/8) :=
        mul_le_mul_of_nonneg_left hcInv (by positivity)
      _ = _ := by dsimp only [C]; ring

end
end PersymmetricExtremals
