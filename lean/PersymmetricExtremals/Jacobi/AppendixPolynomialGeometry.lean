import PersymmetricExtremals.Jacobi.AppendixNodeError
import Mathlib.Algebra.Order.Group.Pointwise.Interval

namespace PersymmetricExtremals

open Real Set Finite.CosineModel
noncomputable section

/-- One-based distance of a node from its nearest endpoint. -/
def appendixPairEdgeIndex {n : ℕ} (i : Fin (n+1)) : ℕ :=
  min (i.val+1) (appendixFarIndex i)

theorem appendixPairEdgeIndex_pos {n : ℕ} (i : Fin (n+1)) : 0<appendixPairEdgeIndex i :=
  lt_min (Nat.succ_pos _) (appendixFarIndex_pos i)

theorem appendixPairEdgeIndex_le_size {n : ℕ} (i : Fin (n+1)) : appendixPairEdgeIndex i≤n+1 :=
  (min_le_left _ _).trans (Nat.succ_le_of_lt i.isLt)

/-- The near half as in the proof of A.10, using the one-based node index. -/
def appendixNearHalf {n : ℕ} (i : Fin (n+1)) : Prop := 2*(i.val+1)≤n+1
instance {n : ℕ} (i : Fin (n+1)) : Decidable (appendixNearHalf i) :=
  inferInstanceAs (Decidable (2*(i.val+1)≤n+1))

theorem appendixPairEdgeIndex_of_near {n : ℕ} {i : Fin (n+1)} (hi : appendixNearHalf i) :
    appendixPairEdgeIndex i=i.val+1 := by
  unfold appendixNearHalf at hi
  have h : i.val+1≤appendixFarIndex i := by unfold appendixFarIndex; omega
  exact min_eq_left h

theorem appendixPairEdgeIndex_of_far {n : ℕ} {i : Fin (n+1)} (hi : ¬appendixNearHalf i) :
    appendixPairEdgeIndex i=appendixFarIndex i := by
  unfold appendixNearHalf at hi
  have h : appendixFarIndex i≤ i.val+1 := by unfold appendixFarIndex; omega
  exact min_eq_right h

def appendixUnshiftValue (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (x-epsilon β n)/(1-epsilon β n)

def appendixOrientedValue (β : ℝ) {n : ℕ} (i : Fin (n+1)) (x : ℝ) : ℝ :=
  if appendixNearHalf i then appendixUnshiftValue β n x else -appendixUnshiftValue β n x

def appendixOrientedAngle (β : ℝ) {n : ℕ} (i : Fin (n+1)) : ℝ :=
  if appendixNearHalf i then modelAngle β i else π-modelAngle β i

theorem appendix_model_shifted_size_bounds {β : ℝ} (hβ : -1<β) (n : ℕ) :
    (3/4)*((n:ℝ)+1)≤shiftedSize β (n+1) ∧
      shiftedSize β (n+1)≤(1+|β/2+1/4|)*((n:ℝ)+1) := by
  simp only [shiftedSize,Nat.cast_add,Nat.cast_one]
  constructor
  · linarith only [hβ,Nat.cast_nonneg (α := ℝ) n]
  · have h₀ := le_abs_self (β/2+1/4)
    have h₁ : 0≤|β/2+1/4| *(n:ℝ) := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg n)
    nlinarith only [h₀,h₁]

theorem appendix_affine_scale_lower {β : ℝ} (hβ : -1<β) (n : ℕ) :
    (8/9:ℝ)≤1-epsilon β n := by
  have hN : (3/4:ℝ)≤shiftedSize β (n+1) := by
    have H := (appendix_model_shifted_size_bounds hβ n).1
    linarith only [H,Nat.cast_nonneg (α := ℝ) n]
  have hN₀ : 0<shiftedSize β (n+1) := shiftedSize_pos hβ (Nat.succ_pos n)
  have hε : epsilon β n≤1/9 := by
    unfold epsilon
    apply (div_le_iff₀ (by positivity : 0<4*shiftedSize β (n+1)^2)).mpr
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/4) hN 2
    nlinarith only [sq_nonneg β,hs]
  linarith only [hε]

/-- The Jacobi and model segment stays within the printed error scale after unshifting. -/
theorem appendix_oriented_near_model {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      ∀ x∈uIcc ((shiftedNodes hβ n).value i) ((articleNodes β hβ (n+1)).value i),
      |appendixOrientedValue β i x-cos (appendixOrientedAngle β i)|≤
        C/(((n:ℝ)+1)^2*(appendixPairEdgeIndex i:ℝ)) := by
  obtain ⟨A,hA,hError⟩ := appendix_node_error hβ
  refine ⟨(9/8)*A,by positivity,?_⟩
  intro n i x hx
  let N := (n:ℝ)+1
  let κ := (appendixPairEdgeIndex i:ℝ)
  let c := 1-epsilon β n
  let x₀ := (shiftedNodes hβ n).value i
  let x₁ := (articleNodes β hβ (n+1)).value i
  let θ := modelAngle β i
  have hN : 0<N := by dsimp only [N]; positivity
  have hκ : 0<κ := by
    dsimp only [κ]
    exact_mod_cast appendixPairEdgeIndex_pos i
  have hc : 0<c := (by norm_num : (0:ℝ)<8/9).trans_le (appendix_affine_scale_lower hβ n)
  have hX₀ : x₀=c*cos θ+epsilon β n := appendix_shiftedNodes_value_cos hβ i
  have hDist : |x-x₀|≤|x₁-x₀| := abs_sub_left_of_mem_uIcc hx
  have hUnshift : |appendixUnshiftValue β n x-cos θ|=|x-x₀|/c := by
    change |(x-epsilon β n)/c-cos θ|=|x-x₀|/c
    rw [show (x-epsilon β n)/c-cos θ=(x-x₀)/c by rw [hX₀]; field_simp [hc.ne']; ring,
      abs_div,abs_of_pos hc]
  have hOri : |appendixOrientedValue β i x-cos (appendixOrientedAngle β i)|=|x-x₀|/c := by
    unfold appendixOrientedValue appendixOrientedAngle
    split_ifs with hi
    · exact hUnshift
    · rw [cos_pi_sub,show -appendixUnshiftValue β n x-(-cos θ)=-(appendixUnshiftValue β n x-cos θ) by ring,
        abs_neg]
      exact hUnshift
  have hκ₀ : κ≤(appendixFarIndex i:ℝ) := by
    dsimp only [κ]
    exact_mod_cast min_le_right (i.val+1) (appendixFarIndex i)
  have hScaled : N^2*|x-x₀|≤A/κ :=
    (mul_le_mul_of_nonneg_left hDist (sq_nonneg _)).trans
      ((hError n i).trans (div_le_div_of_nonneg_left hA.le hκ hκ₀))
  have hScaled' : |x-x₀|≤(A/κ)/N^2 := (le_div_iff₀ (sq_pos_of_pos hN)).mpr (by
    rw [mul_comm]
    exact hScaled)
  change |appendixOrientedValue β i x-cos (appendixOrientedAngle β i)|≤((9/8)*A)/(N^2*κ)
  rw [hOri]
  calc
    _ ≤ ((A/κ)/N^2)/c := div_le_div_of_nonneg_right hScaled' hc.le
    _ ≤ ((A/κ)/N^2)/(8/9) := div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (appendix_affine_scale_lower hβ n)
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

/-- The oriented model angle has the nearest-index scale for every dimension. -/
theorem appendix_oriented_angle_scale {β : ℝ} (hβ : -1<β) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let t := (appendixPairEdgeIndex i:ℝ)/((n:ℝ)+1)
      a*t≤appendixOrientedAngle β i ∧ appendixOrientedAngle β i≤b*t := by
  obtain ⟨A,B,hA,hB,hAngle⟩ := appendix_angle_bounds hβ
  let D := 1+|β/2+1/4|
  have hD : 0<D := by dsimp only [D]; positivity
  refine ⟨A/D,(4/3)*B,div_pos hA hD,by positivity,?_⟩
  intro n i
  let N := (n:ℝ)+1
  let L := shiftedSize β (n+1)
  let κ := (appendixPairEdgeIndex i:ℝ)
  let φ := appendixOrientedAngle β i
  have hN : 0<N := by dsimp only [N]; positivity
  have hL : 0<L := shiftedSize_pos hβ (Nat.succ_pos n)
  have hκ : 0≤κ := by dsimp only [κ]; positivity
  obtain ⟨_,_,hL₁,hL₂,_,_,hR₁,hR₂⟩ := hAngle n i
  have hBds : A*κ/L≤φ ∧ φ≤B*κ/L := by
    dsimp only [φ,κ,appendixOrientedAngle]
    split_ifs with hi
    · rw [appendixPairEdgeIndex_of_near hi,Nat.cast_succ]
      exact ⟨hL₁,hL₂⟩
    · rw [appendixPairEdgeIndex_of_far hi]
      exact ⟨hR₁,hR₂⟩
  obtain ⟨hLlow,hLhigh⟩ := appendix_model_shifted_size_bounds hβ n
  change (A/D)*(κ/N)≤φ ∧ φ≤((4/3)*B)*(κ/N)
  constructor
  · calc
      _ = A*κ/(D*N) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ ≤ A*κ/L := div_le_div_of_nonneg_left (mul_nonneg hA.le hκ) hL hLhigh
      _ ≤ _ := hBds.1
  · calc
      _ ≤ B*κ/L := hBds.2
      _ ≤ B*κ/((3/4)*N) := div_le_div_of_nonneg_left (mul_nonneg hB.le hκ) (by positivity) hLlow
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

/-- Above a fixed index cutoff, the two oriented model angles are in the interior sector. -/
theorem appendix_oriented_angle_upper {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1))
    (hN : |β|+4≤(n:ℝ)+1) :
    appendixOrientedAngle β i≤2*π/3 := by
  let N := (n:ℝ)+1
  let L := shiftedSize β (n+1)
  let k := (i.val:ℝ)+1
  let r := (appendixFarIndex i:ℝ)
  have hL : 0<L := shiftedSize_pos hβ (Nat.succ_pos n)
  have hS : L=N+β/2+1/4 := by dsimp only [L,N,shiftedSize]; push_cast; ring
  have hKr : k+r=N+1 := by
    dsimp only [k,r,N,appendixFarIndex]
    rw [Nat.cast_sub i.isLt.le]
    push_cast
    ring
  dsimp only [appendixOrientedAngle]
  split_ifs with hi
  · have hK : 2*k≤N := by
      dsimp only [appendixNearHalf] at hi
      dsimp only [k,N]
      exact_mod_cast hi
    have hK' : k-1/2≤(2/3)*L := by linarith only [hK,hS,hβ,Nat.cast_nonneg (α := ℝ) n]
    have hAng : modelAngle β i=(k-1/2)*π/L := by
      dsimp only [k,L,modelAngle]
      ring
    rw [hAng]
    apply (div_le_iff₀ hL).mpr
    have H := mul_le_mul_of_nonneg_right hK' pi_pos.le
    nlinarith only [H]
  · have hK : N<2*k := by
      dsimp only [appendixNearHalf] at hi
      have H := lt_of_not_ge hi
      dsimp only [k,N]
      exact_mod_cast H
    have hR : r+β/2-1/4≤(2/3)*L := by
      linarith only [hK,hKr,hS,hN,le_abs_self β]
    rw [modelAngle_far_formula hβ i]
    change (r+β/2-1/4)*π/L≤2*π/3
    apply (div_le_iff₀ hL).mpr
    have H := mul_le_mul_of_nonneg_right hR pi_pos.le
    nlinarith only [H]

end
end PersymmetricExtremals
