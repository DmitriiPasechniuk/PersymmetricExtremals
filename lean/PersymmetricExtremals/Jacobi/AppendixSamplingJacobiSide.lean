import PersymmetricExtremals.Jacobi.AppendixJacobiAngularMajorant
import PersymmetricExtremals.Jacobi.AppendixSamplingGaussComparison

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory
noncomputable section

/-- The clipped continuous norm used to compare the two sampling sums. -/
def appendixSamplingClippedNorm (β : ℝ) (N : ℕ) (f : ℝ[X]) : ℝ :=
  ∫ x in (-1+1/(N:ℝ)^2)..1, |f.eval x|^2*(1+x)^(β/2+1/4)

private theorem sampling_clipped_gauss_integral {β : ℝ} (hβ : -1<β) (n : ℕ)
    (f Q : ℝ[X]) (hDeg : (f^2*Q).natDegree<2*(n+1))
    (hQ : ∀ x∈Icc (-1:ℝ) 1, 0≤Q.eval x) {c : ℝ} (_hc : 0<c)
    (hBound : ∀ x∈Ioo (-1:ℝ) 1, 1/((n+1:ℕ):ℝ)^2≤1+x →
      c*(1+x)^(β/2+1/4)≤Q.eval x*((1-x)^(-1/2:ℝ)*(1+x)^β)) :
    let p := fun x : ℝ => |f.eval x|^2*Q.eval x*((1-x)^(-1/2:ℝ)*(1+x)^β)
    c*appendixSamplingClippedNorm β (n+1) f≤(∫ x in (-1:ℝ)..1, p x) ∧
      (∫ x in (-1:ℝ)..1, p x)=∑ i : Fin (n+1), appendixGaussJacobiWeight hβ i*
        (Q.eval ((articleNodes β hβ (n+1)).value i)*|f.eval ((articleNodes β hβ (n+1)).value i)|^2) := by
  intro p
  let a := -1+1/((n+1:ℕ):ℝ)^2
  let d := fun x : ℝ => |f.eval x|^2*(1+x)^(β/2+1/4)
  have hN : (1:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hA : -1<a := by dsimp only [a]; linarith only [show 0<1/((n+1:ℕ):ℝ)^2 by positivity]
  have hA' : a≤1 := by
    have H : 1/((n+1:ℕ):ℝ)^2≤1 := (div_le_one (by positivity)).mpr
      (by nlinarith only [hN,sq_nonneg (((n+1:ℕ):ℝ)-1)])
    dsimp only [a]
    linarith only [H]
  have hAset : uIcc a (1:ℝ) ⊆ uIcc (-1:ℝ) 1 := by
    rw [uIcc_of_le hA',uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
    exact Icc_subset_Icc_left hA.le
  have hD : IntervalIntegrable d volume (-1) 1 := by
    have H := appendix_jacobi_integrable (a := (0:ℝ)) (by norm_num)
      (show -1<β/2+1/4 by linarith only [hβ]) (f^2)
    simpa only [rpow_zero,one_mul,eval_pow,sq_abs,d,mul_comm] using H
  have hFactor (x : ℝ) : p x=((1-x)^(-1/2:ℝ)*(1+x)^β)*(f^2*Q).eval x := by
    dsimp only [p]
    rw [sq_abs,eval_mul,eval_pow]
    ring
  have hP : IntervalIntegrable p volume (-1) 1 := by
    rw [funext hFactor]
    exact appendix_jacobi_integrable (by norm_num) hβ (f^2*Q)
  have hNonneg : 0≤ᵐ[volume.restrict (Ioc (-1:ℝ) 1)] p := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    have hQ' := hQ x ⟨hx.1.le,hx.2⟩
    have hx₀ : 0≤1-x := sub_nonneg.mpr hx.2
    have hx₁ : 0≤1+x := by linarith only [hx.1]
    dsimp only [p]
    positivity
  constructor
  · change c*(∫ x in a..1, d x)≤_
    rw [←intervalIntegral.integral_const_mul]
    calc
      _ ≤ ∫ x in a..1, p x := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hA' ((hD.mono_set hAset).const_mul c) (hP.mono_set hAset)
        intro x hx
        have hx' : x∈Ioo (-1:ℝ) 1 := ⟨hA.trans hx.1,hx.2⟩
        have hclip : 1/((n+1:ℕ):ℝ)^2≤1+x := by
          have h : -1+1/((n+1:ℕ):ℝ)^2<x := hx.1
          linarith only [h]
        have H := mul_le_mul_of_nonneg_left (hBound x hx' hclip) (sq_nonneg |f.eval x|)
        change c*(|f.eval x|^2*(1+x)^(β/2+1/4))≤|f.eval x|^2*Q.eval x*((1-x)^(-1/2:ℝ)*(1+x)^β)
        exact (H.trans_eq (by ring)).trans_eq' (by ring)
      _ ≤ _ := intervalIntegral.integral_mono_interval hA.le hA' le_rfl hNonneg hP
  · simp_rw [hFactor]
    rw [gauss_jacobi_exactness hβ n (f^2*Q) hDeg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul,eval_pow,sq_abs,mul_comm ((f.eval _)^2)]

/-- The numerical Jacobi side of (A.11), with the exact quadrature and both weight profiles. -/
theorem appendix_sampling_jacobi_side {β : ℝ} (hβ : -1<β) :
    ∃ n₀ : ℕ, ∃ c C : ℝ, 0<c ∧ 0<C ∧
      ∀ n : ℕ, n₀≤n+1 → ∃ Q : ℝ[X], Q.natDegree≤(n+1)/4 ∧
        (∀ i : Fin (n+1),
          let N := (n:ℝ)+1
          let L := ((i.val:ℝ)+1)
          let R := (appendixFarIndex i:ℝ)
          let z := (articleNodes β hβ (n+1)).value i
          let ν := appendixNodeWeightProfile β n i
          let Lambda := appendixGaussJacobiWeight hβ i
          let W := appendixRawWeight hβ i
          let D := N^5*ν^2/(L*R)^2
          let F := (L/N)*(R/N)^(1/2-β)
          c*D≤Lambda ∧ Lambda≤C*D ∧ c*F≤Q.eval z ∧ Q.eval z≤C*F ∧
            c*ν≤Lambda*Q.eval z ∧ Lambda*Q.eval z≤C*ν ∧
            c*W≤Lambda*Q.eval z ∧ Lambda*Q.eval z≤C*W) ∧
        ∀ f : ℝ[X], f.natDegree≤(n+1)/2+1 →
          let p := fun x : ℝ => |f.eval x|^2*Q.eval x*((1-x)^(-1/2:ℝ)*(1+x)^β)
          (f^2*Q).natDegree<2*(n+1) ∧
            c*appendixSamplingClippedNorm β (n+1) f≤(∫ x in (-1:ℝ)..1, p x) ∧
            (∫ x in (-1:ℝ)..1, p x)=∑ i : Fin (n+1), appendixGaussJacobiWeight hβ i*
              (Q.eval ((articleNodes β hβ (n+1)).value i)*|f.eval ((articleNodes β hβ (n+1)).value i)|^2) := by
  obtain ⟨r,hr₀⟩ := exists_nat_gt (max 1 (β-1/2))
  have hr : 0<r := by exact_mod_cast zero_lt_one.trans ((le_max_left _ _).trans_lt hr₀)
  have hrβ : β-1/2<(r:ℝ) := (le_max_right _ _).trans_lt hr₀
  obtain ⟨_,_,l,u,_,_,hl,hu,hQ⟩ := appendix_jacobi_angular_majorant β r hr hrβ
  obtain ⟨a,ha,hClip⟩ := appendix_jacobi_majorant_clipped β
  obtain ⟨d,D,hd,hD,hLambda⟩ := appendix_sampling_gauss_weight_profile hβ
  obtain ⟨b,B,hb,hB,hNode⟩ := appendix_jacobi_majorant_node_profiles hβ
  obtain ⟨g,G,hg,hG,hRaw⟩ := appendix_sampling_raw_weight_profile hβ
  let v := l*b
  let V := u*B
  let c := min (a*l) (min d (min v (min (d*v) (d*v/G))))
  let C := max D (max V (max (D*V) (D*V/g)))
  have hc : 0<c := by dsimp only [c,v]; positivity
  have hC : 0<C := hD.trans_le (le_max_left _ _)
  have hcd : c≤d := (min_le_right _ _).trans (min_le_left _ _)
  have hcv₀ : c≤min v (min (d*v) (d*v/G)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hcv : c≤v := hcv₀.trans (min_le_left _ _)
  have hcMul : c≤d*v := (hcv₀.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcW : c≤d*v/G := (hcv₀.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hCD : D≤C := le_max_left _ _
  have hCV₀ : max V (max (D*V) (D*V/g))≤C := le_max_right _ _
  have hCV : V≤C := (le_max_left _ _).trans hCV₀
  have hCMul : D*V≤C := ((le_max_left _ _).trans (le_max_right _ _)).trans hCV₀
  have hCW : D*V/g≤C := ((le_max_right _ _).trans (le_max_right _ _)).trans hCV₀
  refine ⟨8*r,c,C,hc,hC,?_⟩
  intro n hn
  obtain ⟨q,_,hq,_,hDegree,hQV⟩ := hQ (n+1) hn
  let Q := q^r
  have hQPos (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : 0≤Q.eval x := by
    change 0≤(q^r).eval x
    rw [eval_pow]
    exact pow_nonneg (hq x hx) _
  refine ⟨Q,hDegree,?_,?_⟩
  · intro i
    let N := (n:ℝ)+1
    let L := ((i.val:ℝ)+1)
    let R := (appendixFarIndex i:ℝ)
    let z := (articleNodes β hβ (n+1)).value i
    let ν := appendixNodeWeightProfile β n i
    let Lambda := appendixGaussJacobiWeight hβ i
    let W := appendixRawWeight hβ i
    let T := (1/N)*(R/N)^(2*β+1)
    let F := (L/N)*(R/N)^(1/2-β)
    have hN : 0<N := by dsimp only [N]; positivity
    have hR : 0<R := by dsimp only [R]; exact_mod_cast appendixFarIndex_pos i
    have hF : 0<F := by dsimp only [F,L]; positivity
    have hT : 0<T := by dsimp only [T]; positivity
    have hν : 0<ν := appendixNodeWeightProfile_pos β n i
    have hW : 0<W := appendix_raw_weight_pos hβ i
    have ht := (edgeAngle_properties hβ i).1
    have hz := (edgeAngle_properties hβ i).2
    obtain ⟨hq₀,hq₁⟩ := hQV (edgeAngle hβ i) (by rw [abs_of_nonneg ht.1.le]; exact ht.2.le)
    rw [hz,abs_of_nonneg ht.1.le,Nat.cast_succ] at hq₀ hq₁
    obtain ⟨hnode₀,hnode₁⟩ := hNode n i
    have hqL : v*F≤Q.eval z :=
      ((mul_le_mul_of_nonneg_left hnode₀ hl.le).trans hq₀).trans_eq' (by dsimp only [v]; ring)
    have hqU : Q.eval z≤V*F :=
      (hq₁.trans (mul_le_mul_of_nonneg_left hnode₁ hu.le)).trans_eq (by dsimp only [V]; ring)
    obtain ⟨hLambdaL,hLambdaU⟩ := hLambda n i
    change d*T≤Lambda at hLambdaL
    change Lambda≤D*T at hLambdaU
    have hId := appendix_gauss_weight_profile_printed β n i
    change T=N^5*ν^2/(L*R)^2 at hId
    have hTF : T*F=ν := by
      change ((1/N)*(R/N)^(2*β+1))*((L/N)*(R/N)^(1/2-β))=
        (1/N)*(L/N)*(R/N)^(β+3/2)
      calc
        _ = (1/N)*(L/N)*((R/N)^(2*β+1)*(R/N)^(1/2-β)) := by ring
        _ = _ := by rw [←rpow_add (div_pos hR hN), show (2*β+1)+(1/2-β)=β+3/2 by ring]
    have hMulL : (d*v)*ν≤Lambda*Q.eval z := by
      rw [←hTF,show d*v*(T*F)=(d*T)*(v*F) by ring]
      exact mul_le_mul hLambdaL hqL (by positivity) ((mul_pos hd hT).le.trans hLambdaL)
    have hMulU : Lambda*Q.eval z≤(D*V)*ν := by
      rw [←hTF,show D*V*(T*F)=(D*T)*(V*F) by ring]
      exact mul_le_mul hLambdaU hqU ((mul_pos (mul_pos hl hb) hF).le.trans hqL) (by positivity)
    obtain ⟨hW₀,hW₁⟩ := hRaw n i
    change g*ν≤W at hW₀
    change W≤G*ν at hW₁
    dsimp only
    rw [←hId]
    refine ⟨(mul_le_mul_of_nonneg_right hcd hT.le).trans hLambdaL,
      hLambdaU.trans (mul_le_mul_of_nonneg_right hCD hT.le),
      (mul_le_mul_of_nonneg_right hcv hF.le).trans hqL,
      hqU.trans (mul_le_mul_of_nonneg_right hCV hF.le),
      (mul_le_mul_of_nonneg_right hcMul hν.le).trans hMulL,
      hMulU.trans (mul_le_mul_of_nonneg_right hCMul hν.le),?_,?_⟩
    · calc
        c*W ≤ (d*v/G)*W := mul_le_mul_of_nonneg_right hcW hW.le
        _ ≤ (d*v/G)*(G*ν) := mul_le_mul_of_nonneg_left hW₁ (by positivity)
        _ = (d*v)*ν := by field_simp [hG.ne']
        _ ≤ _ := hMulL
    · calc
        _ ≤ (D*V)*ν := hMulU
        _ = (D*V/g)*(g*ν) := by field_simp [hg.ne']
        _ ≤ (D*V/g)*W := mul_le_mul_of_nonneg_left hW₀ (by positivity)
        _ ≤ C*W := mul_le_mul_of_nonneg_right hCW hW.le
  · intro f hf
    have hN : 4≤n+1 := by omega
    have hP : (f^2*Q).natDegree<2*(n+1) := by
      have hDegQ : Q.natDegree≤(n+1)/4 := hDegree
      have h := natDegree_mul_le (p := f^2) (q := Q)
      have h' := natDegree_pow_le (p := f) (n := 2)
      omega
    have H := sampling_clipped_gauss_integral hβ n f Q hP hQPos hc
      (fun x hx hclip => (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (rpow_nonneg (by linarith only [hx.1]) _)).trans
        (hClip (n+1) (Nat.succ_pos n) Q l hl (fun t ht => (hQV t ht).1) x hx hclip))
    exact ⟨hP,H⟩

end
end PersymmetricExtremals
