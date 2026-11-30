import PersymmetricExtremals.Jacobi.AppendixChristoffelComparison
import PersymmetricExtremals.Jacobi.AppendixChristoffelWeightTransfer
import PersymmetricExtremals.Jacobi.AppendixCouplingRatios

/-!
# Transfer of the ground state and of the Green diagonal (Appendix A.6)

The ground states of the persymmetric matrix and of the shifted cosine
model are compared through the Christoffel functions at their top nodes, and the
conductances through the monic norm ratios. The comparison part of Lemma A.2
then transfers the Green diagonal with relative error `O(1/n)`.
-/

namespace PersymmetricExtremals

noncomputable section

open scoped BigOperators

/-- The comparison part of Lemma A.2 for two irreducible chains. -/
theorem groundTransfer_network_comparison {n : ℕ} (J J' : Chains.Jacobi (n + 1))
    (hJ : J.Irreducible) (hJ' : J'.Irreducible)
    (hsp : ∀ x ∈ spectrum ℝ J.matrix, x < 1) (hsp' : ∀ x ∈ spectrum ℝ J'.matrix, x < 1)
    (i : Fin (n + 1)) (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε < 1)
    (hg : ∀ k, Finite.groundConductance J' (Finite.groundState J' hJ') k /
      Finite.groundConductance J (Finite.groundState J hJ) k ∈ Set.Icc (1-ε) (1+ε))
    (hc : ∀ k, Finite.edgeConductance J' (Finite.groundState J' hJ') k /
      Finite.edgeConductance J (Finite.groundState J hJ) k ∈ Set.Icc (1-ε) (1+ε))
    (hi : (Finite.groundState J' hJ' i)^2 / (Finite.groundState J hJ i)^2 ∈ Set.Icc (1-ε) (1+ε)) :
    |J'.green i i / J.green i i - 1| ≤ 2 * ε / (1 - ε) :=
  Finite.network_relative_stability J J' _ _ hsp hsp'
    (Finite.groundState_mulVec J hJ) (Finite.groundState_mulVec J' hJ')
    (Finite.groundState_pos J hJ) (Finite.groundState_pos J' hJ') i ε hε hε' hg
    (Finite.groundState_edgeConductance_pos J hJ) hc hi

open PersymmetricExtremals.Chains PersymmetricExtremals.Finite in
private theorem groundTransfer_normalizedLeading_top {n : ℕ} (J : Jacobi (n+1))
    (hJ : J.Irreducible) (i : Fin (n+1)) :
    (normalizedLeading J i.val).eval (topEigenvalue J)=groundState J hJ i := by
  let S := orderedJacobiNodes J hJ
  let B : Fiber (n+1) S.polynomial := ⟨J,hJ,orderedJacobiNodes_charpoly J hJ⟩
  let M := groundStateMeasure J hJ
  have hR : M.reconstructed=J := congrArg Subtype.val (reconstruct_spectralWeights S B)
  have hp := normalizedLeading_eq_orthogonalPolynomial M i
  rw [hR] at hp
  rw [hp]
  exact (groundState_polynomial_evaluation J hJ i).symm

open PersymmetricExtremals.Chains PersymmetricExtremals.Finite in
private theorem groundTransfer_measure_polynomial_top {n : ℕ} (M : Finite.DiscreteMeasure (n+1))
    (J : Jacobi (n+1)) (hJ : J.Irreducible) (hRec : M.reconstructed=J)
    (hTop : M.node 0=topEigenvalue J) (i : Fin (n+1)) :
    (M.orthogonalPolynomial i).eval (M.node 0)=groundState J hJ i := by
  rw [← normalizedLeading_eq_orthogonalPolynomial M i,hRec,hTop]
  exact groundTransfer_normalizedLeading_top J hJ i

open PersymmetricExtremals.Chains PersymmetricExtremals.Finite in
private theorem groundTransfer_top_of_nodes {n : ℕ} (J : Jacobi (n+1))
    (S : Nodes (n+1)) (hSpec : spectrum ℝ J.matrix=Set.range S.value) :
    S.value 0=topEigenvalue J := by
  have hs : IsGreatest (spectrum ℝ J.matrix) (S.value 0) := by
    rw [hSpec]
    refine ⟨⟨0,rfl⟩,?_⟩
    rintro x ⟨i,rfl⟩
    exact S.strictAnti.antitone (Fin.zero_le i)
  exact le_antisymm ((topEigenvalue_max J).2 hs.1) (hs.2 (topEigenvalue_max J).1)

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
private theorem groundTransfer_actual_models {β : ℝ} (hβ : -1<β) (n : ℕ) :
    let M₀ := shiftedModelMeasure hβ n
    let Mₛ := appendixTargetMeasure hβ n
    let J₀ := shiftedModel hβ n
    let Jₛ := (persymmetricJacobi β hβ n).val
    M₀.reconstructed=J₀ ∧ Mₛ.reconstructed=Jₛ ∧
    M₀.node 0=topEigenvalue J₀ ∧ Mₛ.node 0=topEigenvalue Jₛ := by
  intro M₀ Mₛ J₀ Jₛ
  let S₀ := shiftedNodes hβ n
  let S := articleNodes β hβ (n+1)
  let J : closedFiber β hβ (n+1) := ⟨Jₛ,(persymmetricJacobi β hβ n).property.2⟩
  refine ⟨congrArg Subtype.val (reconstruct_spectralWeights S₀ (shiftedModelFiber hβ n)),
    rfl,groundTransfer_top_of_nodes J₀ S₀ (shiftedModel_spectrum hβ),
    groundTransfer_top_of_nodes Jₛ S (closedFiber_spectrum hβ J)⟩

open PersymmetricExtremals.Finite Polynomial in
private theorem groundTransfer_christoffel_one {n : ℕ}
    (M : Finite.DiscreteMeasure (n+1)) (y : ℝ) :
    M.christoffelValue 1 y=1 := by
  simp only [DiscreteMeasure.christoffelValue,M.christoffelKernel_sum,Finset.sum_range_one,
    normalizedLeading_zero,eval_one,one_mul,inv_one]

open PersymmetricExtremals.Chains PersymmetricExtremals.Finite Polynomial in
private theorem groundTransfer_kernel_step {n : ℕ} (M : Finite.DiscreteMeasure (n+1))
    (J : Jacobi (n+1)) (hJ : J.Irreducible) (hRec : M.reconstructed=J)
    (hTop : M.node 0=topEigenvalue J) (i : Fin (n+1)) :
    M.christoffelKernel (i.val+1) (M.node 0) (M.node 0)-
      M.christoffelKernel i.val (M.node 0) (M.node 0)=(groundState J hJ i)^2 := by
  rw [M.christoffelKernel_sum,M.christoffelKernel_sum,Finset.sum_range_succ,
    add_sub_cancel_left,normalizedLeading_eq_orthogonalPolynomial M i,
    groundTransfer_measure_polynomial_top M J hJ hRec hTop i,pow_two]

open PersymmetricExtremals.Chains PersymmetricExtremals.Finite Matrix in
private theorem groundTransfer_ground_rev {n : ℕ} (J : Jacobi (n+1)) (hJ : J.Irreducible)
    (hRev : J.matrix.submatrix Fin.rev Fin.rev=J.matrix) (i : Fin (n+1)) :
    groundState J hJ i.rev=groundState J hJ i := by
  let u := groundState J hJ
  let c := u (0 : Fin (n+1)).rev
  let w := u ∘ Fin.revPerm
  let v : Fin (n+1) → ℝ := c⁻¹ • w
  have hc : 0<c := groundState_pos J hJ _
  have hw : J.matrix *ᵥ w=topEigenvalue J • w := by
    have hs : J.matrix.submatrix Fin.revPerm Fin.revPerm=J.matrix := hRev
    calc
      _ = J.matrix.submatrix Fin.revPerm Fin.revPerm *ᵥ w := by rw [hs]
      _ = (J.matrix *ᵥ u) ∘ Fin.revPerm := by
        rw [Matrix.submatrix_mulVec_equiv]
        have he : w ∘ Fin.revPerm.symm=u := by
          funext k
          exact congrArg u (Fin.revPerm.apply_symm_apply k)
        rw [he]
      _ = _ := by rw [groundState_mulVec J hJ]; rfl
  have hv : J.matrix *ᵥ v=topEigenvalue J • v := by
    unfold v
    rw [Matrix.mulVec_smul,hw,smul_comm]
  have h0 : v 0=1 := inv_mul_cancel₀ hc.ne'
  have h := groundState_unique J hJ v hv h0
  have hRel (k : Fin (n+1)) : u k.rev=c*u k := by
    have hk := congrFun h k
    change c⁻¹*u k.rev=u k at hk
    rw [← hk,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  have hSquare := hRel (0 : Fin (n+1)).rev
  rw [Fin.rev_rev] at hSquare
  change u 0=c*c at hSquare
  rw [show u 0=1 from groundState_first J hJ] at hSquare
  have hProduct : (c-1)*(c+1)=0 := by nlinarith only [hSquare]
  have hc₁ : c=1 := sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_right (by positivity))
  change u i.rev=u i
  rw [hRel i,hc₁,one_mul]


open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
/-- Exact kernel and ground-state identities for the two measures used in A.14. -/
theorem groundTransfer_christoffel_exact {β : ℝ} (hβ : -1<β) (n : ℕ) :
    let M₀ := shiftedModelMeasure hβ n
    let Mₛ := appendixTargetMeasure hβ n
    let y := M₀.node 0
    let z := Mₛ.node 0
    let K₀ (m : ℕ) := M₀.christoffelKernel m y y
    let Kₛ (m : ℕ) := Mₛ.christoffelKernel m z z
    let e := appendixChristoffelError hβ n
    let a := (appendixRawMass hβ n)⁻¹*appendixSmoothedCutoffProduct hβ n y
    let u₀ := groundState (shiftedModel hβ n) (shiftedModelFiber hβ n).property.1
    let uₛ := groundState (persymmetricJacobi β hβ n).val (persymmetricJacobi β hβ n).property.1
    M₀.christoffelValue 1 y=1 ∧ Mₛ.christoffelValue 1 z=1 ∧
    a=(1+e 1)⁻¹ ∧ (∀ m : ℕ, 0<m → 0<1+e m ∧ Kₛ m=K₀ m*(1+e 1)/(1+e m)) ∧
    u₀ 0=1 ∧ uₛ 0=1 ∧
    (∀ i : Fin (n+1),
      K₀ (i.val+1)-K₀ i.val=(u₀ i)^2 ∧ Kₛ (i.val+1)-Kₛ i.val=(uₛ i)^2) ∧
    ∀ i : Fin (n+1), (0:ℕ) < i.val →
      (uₛ i)^2-(1+e 1)*(u₀ i)^2/(1+e (i.val+1)) =
        ((1+e 1)*K₀ i.val*(e i.val-e (i.val+1)))/((1+e i.val)*(1+e (i.val+1))) := by
  intro M₀ Mₛ y z K₀ Kₛ e a u₀ uₛ
  have hΛ₀ := groundTransfer_christoffel_one M₀ y
  have hΛₛ := groundTransfer_christoffel_one Mₛ z
  have ha : 0<a := mul_pos (inv_pos_of_pos (appendix_raw_mass_pos hβ n))
    (appendix_smoothed_cutoff_all_sizes_pos hβ n y)
  have hE (m : ℕ) (hm : 0<m) : 0<1+e m := by
    change 0<1+(Mₛ.christoffelValue m z/(a*M₀.christoffelValue m y)-1)
    rw [show 1+(Mₛ.christoffelValue m z/(a*M₀.christoffelValue m y)-1)=
      Mₛ.christoffelValue m z/(a*M₀.christoffelValue m y) by ring]
    exact div_pos (inv_pos_of_pos (Mₛ.christoffelKernel_pos hm z))
      (mul_pos ha (inv_pos_of_pos (M₀.christoffelKernel_pos hm y)))
  have hA : a=(1+e 1)⁻¹ := by
    have h := appendix_christoffel_error_identity hβ n 1 (by decide)
    change Mₛ.christoffelValue 1 z=a*M₀.christoffelValue 1 y*(1+e 1) at h
    rw [hΛₛ,hΛ₀,mul_one] at h
    rw [← one_div]
    exact (eq_div_iff (hE 1 (by decide)).ne').2 h.symm
  have hK (m : ℕ) (hm : 0<m) : Kₛ m=K₀ m*(1+e 1)/(1+e m) := by
    have h := appendix_christoffel_error_identity hβ n m hm
    change (Kₛ m)⁻¹=a*(K₀ m)⁻¹*(1+e m) at h
    calc
      Kₛ m = ((Kₛ m)⁻¹)⁻¹ := (inv_inv _).symm
      _ = _ := by
        rw [h,hA]
        simp only [mul_inv,inv_inv,div_eq_mul_inv]
        ring
  obtain ⟨hR₀,hRₛ,hT₀,hTₛ⟩ := groundTransfer_actual_models hβ n
  have hStep (i : Fin (n+1)) :
      K₀ (i.val+1)-K₀ i.val=(u₀ i)^2 ∧ Kₛ (i.val+1)-Kₛ i.val=(uₛ i)^2 :=
    ⟨groundTransfer_kernel_step M₀ _ (shiftedModelFiber hβ n).property.1 hR₀ hT₀ i,
      groundTransfer_kernel_step Mₛ _ (persymmetricJacobi β hβ n).property.1 hRₛ hTₛ i⟩
  refine ⟨hΛ₀,hΛₛ,hA,fun m hm => ⟨hE m hm,hK m hm⟩,
    groundState_first _ _,groundState_first _ _,hStep,?_⟩
  intro i hi
  rw [← (hStep i).1,← (hStep i).2,hK _ (Nat.succ_pos _),hK _ hi]
  field_simp [(hE i.val hi).ne',(hE (i.val+1) (Nat.succ_pos _)).ne']
  ring


open Real in
private theorem groundTransfer_reciprocal_bound {t v : ℝ} (ht : t≤1/2) (hv : |v|≤t) :
    |(1+v)⁻¹-1|≤2*t := by
  have hd : 1/2≤1+v := by linarith only [(abs_le.1 hv).1,ht]
  have hp : 0<1+v := (by norm_num : (0:ℝ)<1/2).trans_le hd
  rw [show (1+v)⁻¹-1=-v/(1+v) by field_simp [hp.ne']; ring,
    abs_div,abs_neg,abs_of_pos hp]
  exact (div_le_div₀ ((abs_nonneg _).trans hv) hv (by norm_num) hd).trans_eq (by ring)

open Real in
private theorem groundTransfer_ground_ratio_bound {t a b m k x y e₁ e e' : ℝ}
    (ht₀ : 0≤t) (ht : t≤1/2) (ha : 0<a) (hb : 0<b) (hm : 1≤m)
    (hk : 0≤k) (hK : k≤b*m^2) (hY : a*(m+1)≤y)
    (h₁ : |e₁|≤t) (he : |e|≤t/m) (he' : |e'|≤t/m)
    (hExact : x-(1+e₁)*y/(1+e')=(1+e₁)*k*(e-e')/((1+e)*(1+e'))) :
    |x/y-1|≤(12*b/a+4)*t := by
  have hp : 0<m := zero_lt_one.trans_le hm
  have hy : 0<y := (mul_pos ha (by linarith only [hm])).trans_le hY
  have hSmall : t/m≤t := div_le_self ht₀ hm
  have hE : 1/2≤1+e := by linarith only [(abs_le.1 (he.trans hSmall)).1,ht]
  have hE' : 1/2≤1+e' := by linarith only [(abs_le.1 (he'.trans hSmall)).1,ht]
  have hE₁ : 0≤1+e₁ := by linarith only [(abs_le.1 h₁).1,ht]
  have hE₁' : 1+e₁≤3/2 := by linarith only [(abs_le.1 h₁).2,ht]
  have hEpos : 0<1+e := (by norm_num : (0:ℝ)<1/2).trans_le hE
  have hE'pos : 0<1+e' := (by norm_num : (0:ℝ)<1/2).trans_le hE'
  have hDen : 1/4≤(1+e)*(1+e') := (by norm_num : (1/4:ℝ)=(1/2)*(1/2)).le.trans
    (mul_le_mul hE hE' (by norm_num) hEpos.le)
  have hErr : |e-e'|≤2*(t/m) :=
    (abs_sub _ _).trans ((add_le_add he he').trans_eq (by ring))
  have hTerms :
      |x-(1+e₁)*y/(1+e')|≤12*b*t*m := by
    rw [hExact,abs_div,abs_mul,abs_mul,abs_of_nonneg hE₁,abs_of_nonneg hk,
      abs_of_pos (mul_pos hEpos hE'pos)]
    have hNum : (1+e₁)*k*|e-e'|≤(3/2)*(b*m^2)*(2*(t/m)) :=
      mul_le_mul (mul_le_mul hE₁' hK hk (by norm_num)) hErr (abs_nonneg _) (by positivity)
    calc
      _ ≤ ((3/2)*(b*m^2)*(2*(t/m)))/(1/4) :=
        div_le_div₀ (by positivity) hNum (by norm_num) hDen
      _ = _ := by field_simp [hp.ne']; ring
  have hCoef : |(1+e₁)/(1+e')-1|≤4*t := by
    rw [show (1+e₁)/(1+e')-1=(e₁-e')/(1+e') by field_simp [hE'pos.ne']; ring,
      abs_div,abs_of_pos hE'pos]
    have hU : |e₁-e'|≤2*t :=
      (abs_sub _ _).trans ((add_le_add h₁ (he'.trans hSmall)).trans_eq (by ring))
    exact (div_le_div₀ (by positivity) hU (by norm_num) hE').trans_eq (by ring)
  have hPoint : |x-y|≤12*b*t*m+(4*t)*y := by
    rw [show x-y=(x-(1+e₁)*y/(1+e'))+((1+e₁)/(1+e')-1)*y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hy]
    exact add_le_add hTerms (mul_le_mul_of_nonneg_right hCoef hy.le)
  have hM : m≤y/a := (le_div_iff₀ ha).2 (by
    calc
      _ ≤ a*(m+1) := by nlinarith only [ha]
      _ ≤ _ := hY)
  have hAbs : |x-y|≤(12*b/a+4)*t*y := by
    calc
      _ ≤ 12*b*t*m+(4*t)*y := hPoint
      _ ≤ 12*b*t*(y/a)+(4*t)*y :=
        add_le_add (mul_le_mul_of_nonneg_left hM (by positivity)) le_rfl
      _ = _ := by ring
  rw [show x/y-1=(x-y)/y by rw [sub_div,div_self hy.ne'],abs_div,abs_of_pos hy]
  exact (div_le_iff₀ hy).2 hAbs

private theorem groundTransfer_absorb_small (f : (n : ℕ) → Fin (n+1) → ℝ)
    (n₀ : ℕ) {A : ℝ} (hA : 0<A)
    (h : ∀ n≥n₀, ∀ i : Fin (n+1), |f n i|≤A/((n:ℝ)+1)) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1), |f n i|≤C/((n:ℝ)+1) := by
  let Q (n : ℕ) := ∑ i : Fin (n+1), ((n:ℝ)+1)*|f n i|
  let B := ∑ n ∈ Finset.range n₀, Q n
  have hQ (n : ℕ) : 0≤Q n := Finset.sum_nonneg (fun _ _ => by positivity)
  have hB : 0≤B := Finset.sum_nonneg (fun n _ => hQ n)
  refine ⟨A+B,add_pos_of_pos_of_nonneg hA hB,?_⟩
  intro n i
  have hN : 0<(n:ℝ)+1 := by positivity
  by_cases hn : n₀≤n
  · exact (h n hn i).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB) hN.le)
  · apply (le_div_iff₀ hN).2
    rw [mul_comm]
    calc
      _ ≤ Q n := Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i)
      _ ≤ B := Finset.single_le_sum (fun k _ => hQ k) (Finset.mem_range.2 (lt_of_not_ge hn))
      _ ≤ _ := le_add_of_nonneg_left hA.le


open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
def groundTransfer_A14_input {β : ℝ} (hβ : -1<β) : Prop :=
  ∃ C > (0:ℝ), ∀ n m : ℕ, 0<m → m≤(n+1)/2+1 →
    |appendixChristoffelError hβ n m|≤C/(((n:ℝ)+1)*(m:ℝ))

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
/-- Uniform ground-state transfer, conditional only on the A.14 error estimate. -/
theorem groundTransfer_state_of_A14 {β : ℝ} (hβ : -1<β)
    (hA14 : groundTransfer_A14_input hβ) :
    ∃ C > (0:ℝ), ∀ n : ℕ,
      let N := (n:ℝ)+1
      let a := (appendixRawMass hβ n)⁻¹*
        appendixSmoothedCutoffProduct hβ n ((shiftedModelMeasure hβ n).node 0)
      let u₀ := groundState (shiftedModel hβ n) (shiftedModelFiber hβ n).property.1
      let uₛ := groundState (persymmetricJacobi β hβ n).val (persymmetricJacobi β hβ n).property.1
      |a-1|≤C/N ∧
      (∀ i : Fin (n+1), |(uₛ i)^2/(u₀ i)^2-1|≤C/N) ∧
      (∀ i : Fin (n+1), 2*i.val≤n → |(uₛ i)^2-(u₀ i)^2|≤C*((i.val:ℝ)+1)/N) ∧
      (∀ i : Fin (n+1), u₀ i.rev=u₀ i ∧ uₛ i.rev=uₛ i) := by
  obtain ⟨D,hD,hErr⟩ := hA14
  obtain ⟨a,b,ha,hb,hU⟩ := appendix_model_top_growth hβ
  obtain ⟨l,L,hl,_hL,hLambda⟩ := appendix_model_christoffel_baseline hβ
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (2*D)
  let A := (12*l⁻¹/a+4)*D
  have hA : 0<A := by unfold A; positivity
  have hAD : 2*D≤A := by
    have ht := mul_nonneg (show 0≤12*l⁻¹/a by positivity) hD.le
    unfold A
    nlinarith only [hD,ht]
  let u₀ (n : ℕ) := groundState (shiftedModel hβ n) (shiftedModelFiber hβ n).property.1
  let uₛ (n : ℕ) := groundState (persymmetricJacobi β hβ n).val
    (persymmetricJacobi β hβ n).property.1
  let p (n : ℕ) := (appendixRawMass hβ n)⁻¹*
    appendixSmoothedCutoffProduct hβ n ((shiftedModelMeasure hβ n).node 0)
  let f (n : ℕ) (i : Fin (n+1)) := max |(uₛ n i)^2/(u₀ n i)^2-1| |p n-1|
  have hr (n : ℕ) (i : Fin (n+1)) : u₀ n i.rev=u₀ n i ∧ uₛ n i.rev=uₛ n i :=
    ⟨groundTransfer_ground_rev _ _ (shiftedModel_persymmetric hβ) i,
      groundTransfer_ground_rev _ _ (persymmetricFiber_symmetric _) i⟩
  have hGrowth (n : ℕ) (i : Fin (n+1)) (hi : 2*i.val≤n) :
      a*((i.val:ℝ)+1)≤(u₀ n i)^2 ∧ (u₀ n i)^2≤b*((i.val:ℝ)+1) := by
    obtain ⟨hRec,_,hTop,_⟩ := groundTransfer_actual_models hβ n
    have hEval := groundTransfer_measure_polynomial_top (shiftedModelMeasure hβ n)
      _ (shiftedModelFiber hβ n).property.1 hRec hTop i
    have hI : (2:ℝ)*(i.val:ℝ)≤n := by exact_mod_cast hi
    obtain ⟨hLo,hHi,_⟩ := hU n i (by linarith only [hI])
    change a*((i.val:ℝ)+1)≤
      ((shiftedModelMeasure hβ n).orthogonalPolynomial i).eval ((shiftedModelMeasure hβ n).node 0)^2 at hLo
    change ((shiftedModelMeasure hβ n).orthogonalPolynomial i).eval ((shiftedModelMeasure hβ n).node 0)^2≤
      b*((i.val:ℝ)+1) at hHi
    rw [hEval] at hLo hHi
    exact ⟨hLo,hHi⟩
  have hAsymptotic (n : ℕ) (hn : n₀≤n) (i : Fin (n+1)) : |f n i|≤A/((n:ℝ)+1) := by
    let N := (n:ℝ)+1
    let t := D/N
    let M₀ := shiftedModelMeasure hβ n
    let y := M₀.node 0
    let e := appendixChristoffelError hβ n
    have hN : 0<N := by unfold N; positivity
    have ht₀ : 0≤t := div_nonneg hD.le hN.le
    have ht : t≤1/2 := (div_le_iff₀ hN).2 (by
      have h := hn₀.trans (by exact_mod_cast hn : (n₀:ℝ)≤n)
      unfold N
      linarith only [h])
    have h1 : |e 1|≤t := by simpa only [e,t,N,Nat.cast_one,mul_one] using hErr n 1 (by decide) (by omega)
    obtain ⟨_,_,hp,_,_,_,_,hDiff⟩ := groundTransfer_christoffel_exact hβ n
    have hP : |p n-1|≤A/N := by
      rw [show p n=(1+e 1)⁻¹ from hp]
      exact (groundTransfer_reciprocal_bound ht h1).trans (by
        unfold t
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hAD hN.le)
    have hLeft (j : Fin (n+1)) (hj : 2*j.val≤n) : |(uₛ n j)^2/(u₀ n j)^2-1|≤A/N := by
      by_cases hj₀ : 0<j.val
      · have hj₁ : 1≤(j.val:ℝ) := by exact_mod_cast hj₀
        have hjN : (j.val:ℝ)≤((n:ℝ)+1)/2+1 := by
          have hI : (2:ℝ)*(j.val:ℝ)≤n := by exact_mod_cast hj
          linarith only [hI]
        have hM : 0<(j.val:ℝ) := zero_lt_one.trans_le hj₁
        have hK := (M₀.christoffelKernel_pos hj₀ y).le
        have hKa : M₀.christoffelKernel j.val y y≤l⁻¹*(j.val:ℝ)^2 := by
          have hΛ := (hLambda n j.val hj₀ j.isLt.le hjN).1
          have h := inv_anti₀ (div_pos hl (sq_pos_of_pos hM)) hΛ
          change ((M₀.christoffelKernel j.val y y)⁻¹)⁻¹≤(l/(j.val:ℝ)^2)⁻¹ at h
          rw [inv_inv,inv_div] at h
          simpa only [div_eq_mul_inv,mul_comm] using h
        have hMerr : |e j.val|≤t/(j.val:ℝ) := by
          rw [div_div]
          exact hErr n j.val hj₀ (by omega)
        have hNX : |e (j.val+1)|≤t/(j.val:ℝ) := by
          have h := hErr n (j.val+1) (by omega) (by omega)
          change |e (j.val+1)|≤D/(N*((j.val+1:ℕ):ℝ)) at h
          rw [← div_div,Nat.cast_succ] at h
          exact h.trans (div_le_div_of_nonneg_left ht₀ hM (by linarith))
        have hC := groundTransfer_ground_ratio_bound ht₀ ht ha (inv_pos_of_pos hl) hj₁ hK hKa
          (hGrowth n j hj).1 h1 hMerr hNX (hDiff j hj₀)
        exact hC.trans_eq (by unfold t A; ring)
      · have he : j=0 := Fin.ext (Nat.eq_zero_of_not_pos hj₀)
        have h0 : u₀ n 0=1 := groundState_first _ _
        have hs : uₛ n 0=1 := groundState_first _ _
        rw [he,h0,hs]
        norm_num
        positivity
    have hR : |(uₛ n i)^2/(u₀ n i)^2-1|≤A/N := by
      by_cases hi : 2*i.val≤n
      · exact hLeft i hi
      · have hi' : 2*i.rev.val≤n := by rw [Fin.val_rev]; omega
        rw [← (hr n i).1,← (hr n i).2]
        exact hLeft i.rev hi'
    have hf : f n i≥0 := le_trans (abs_nonneg _) (le_max_left _ _)
    rw [abs_of_nonneg hf]
    exact max_le hR hP
  obtain ⟨B,hB,hBound⟩ := groundTransfer_absorb_small f n₀ hA hAsymptotic
  let C := B*(1+b)
  have hC : 0<C := by unfold C; positivity
  have hBC : B≤C := by unfold C; nlinarith only [mul_nonneg hB.le hb.le]
  refine ⟨C,hC,?_⟩
  intro n
  let N := (n:ℝ)+1
  have hN : 0<N := by unfold N; positivity
  have hR (i : Fin (n+1)) : |(uₛ n i)^2/(u₀ n i)^2-1|≤B/N :=
    (le_max_left _ _).trans ((le_abs_self _).trans (hBound n i))
  refine ⟨?_,fun i => (hR i).trans (div_le_div_of_nonneg_right hBC hN.le),?_,hr n⟩
  · exact ((le_max_right _ _).trans ((le_abs_self _).trans (hBound n 0))).trans
      (div_le_div_of_nonneg_right hBC hN.le)
  · intro i hi
    have hU₀ : 0<(u₀ n i)^2 := sq_pos_of_pos (groundState_pos _ _ i)
    have hRewrite : (uₛ n i)^2/(u₀ n i)^2-1=((uₛ n i)^2-(u₀ n i)^2)/(u₀ n i)^2 := by
      rw [sub_div,div_self hU₀.ne']
    have h := hR i
    rw [hRewrite,abs_div,abs_of_pos hU₀] at h
    calc
      _ ≤ (B/N)*(u₀ n i)^2 := (div_le_iff₀ hU₀).1 h
      _ ≤ (B/N)*(b*((i.val:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (hGrowth n i hi).2 (div_nonneg hB.le hN.le)
      _ ≤ (C/N)*((i.val:ℝ)+1) := by
        have hBC' : B*b≤C := by unfold C; nlinarith only [hB]
        have hD := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBC' hN.le)
          (show 0≤(i.val:ℝ)+1 by positivity)
        convert hD using 1
        ring
      _ = _ := by ring


open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel Real in
/-- The all-size top-node gap and the relative improvement in the leakage
  coefficient used in the conclusion of A.15. -/
theorem groundTransfer_top_gap {β : ℝ} (hβ : -1<β) :
    ∃ c D : ℝ, 0<c ∧ 0<D ∧ ∀ n : ℕ,
      let N := (n:ℝ)+1
      let y := (shiftedNodes hβ n).value 0
      let z := (articleNodes β hβ (n+1)).value 0
      c/N^2≤1-y ∧ |z-y|≤D/N^5 ∧ |(1-z)/(1-y)-1|≤(D/c)/N^3 := by
  obtain ⟨A,hA,hFine⟩ := appendix_fine_node_error hβ
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (max 4 ((4/3)*(1+|1/4-β^2|)))
  let F (n : ℕ) (_i : Fin (n+1)) :=
    (((n:ℝ)+1)^4)*((articleNodes β hβ (n+1)).value 0-(shiftedNodes hβ n).value 0)
  have hAsym (n : ℕ) (hn : n₀≤n) (i : Fin (n+1)) : |F n i|≤A/((n:ℝ)+1) := by
    let N := (n:ℝ)+1
    let S := shiftedSize β (n+1)
    have hN : 0<N := by unfold N; positivity
    have hN' : max 4 ((4/3)*(1+|1/4-β^2|))≤N := hn₀.trans (by
      have h : (n₀:ℝ)≤n := by exact_mod_cast hn
      unfold N
      linarith only [h])
    have hS : (3/4)*N≤S := by
      simpa only [N,S,Nat.cast_succ] using shiftedSize_lower hβ (Nat.succ_pos n)
    have hSize : 1+|1/4-β^2|≤S := by
      have h := (le_max_right (4:ℝ) ((4/3)*(1+|1/4-β^2|))).trans hN'
      linarith only [h,hS]
    have hLeft : ((0:Fin (n+1)).val:ℝ)+1≤N/4 := by
      have h := (le_max_left (4:ℝ) ((4/3)*(1+|1/4-β^2|))).trans hN'
      simp only [Fin.val_zero,Nat.cast_zero,zero_add]
      linarith only [h]
    have hClose := hFine n (0:Fin (n+1)) (appendix_shiftedNode_near_top hβ _ hSize hLeft)
    simp only [Fin.val_zero,Nat.cast_zero,zero_add,mul_one] at hClose
    unfold F
    rw [abs_mul,abs_of_nonneg (by positivity)]
    calc
      _ ≤ N^4*(A/N^5) := mul_le_mul_of_nonneg_left hClose (by positivity)
      _ = A/N := by field_simp [hN.ne']
  obtain ⟨D,hD,hShift⟩ := groundTransfer_absorb_small F n₀ hA hAsym
  let B := 1+|(β+1/2)/2|
  let c := 1/(4*B^2)
  have hB : 0<B := by unfold B; positivity
  have hc : 0<c := by unfold c; positivity
  refine ⟨c,D,hc,hD,?_⟩
  intro n N y z
  let S := shiftedSize β (n+1)
  let φ := modelAngle β (0:Fin (n+1))
  let ε := epsilon β n
  have hN₁ : 1≤N := by unfold N; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hN : 0<N := zero_lt_one.trans_le hN₁
  have hSL : (3/4)*N≤S := by simpa only [S,N,Nat.cast_succ] using shiftedSize_lower hβ (Nat.succ_pos n)
  have hS₀ : (3/4:ℝ)≤S := by linarith only [hSL,hN₁]
  have hS : 0<S := (by norm_num : (0:ℝ)<3/4).trans_le hS₀
  have hSU : S≤B*N := by
    have h := mul_le_mul_of_nonneg_left hN₁ (abs_nonneg ((β+1/2)/2))
    unfold S B shiftedSize
    rw [Nat.cast_succ]
    change N+(β+1/2)/2≤(1+|(β+1/2)/2|)*N
    nlinarith only [h,le_abs_self ((β+1/2)/2)]
  have hAngle : φ=π/(2*S) := by
    simp only [φ,modelAngle,Fin.val_zero,Nat.cast_zero,zero_add,S]
    ring
  have hAngle₀ : 0≤φ := by rw [hAngle]; positivity
  have hAngle₁ : φ≤π := by
    rw [hAngle]
    apply (div_le_iff₀ (by positivity : 0<2*S)).2
    have h := mul_le_mul_of_nonneg_left hS₀ pi_pos.le
    nlinarith only [h,pi_pos]
  have hSine : 1/(2*S)≤sin (φ/2) := by
    have h := mul_le_sin (x := φ/2) (by linarith only [hAngle₀]) (by linarith only [hAngle₁])
    rw [show 2/π*(φ/2)=1/(2*S) by rw [hAngle]; field_simp [pi_ne_zero,hS.ne']] at h
    exact h
  have hCos : 1/(2*S^2)≤1-cos φ := by
    have h := pow_le_pow_left₀ (by positivity : 0≤1/(2*S)) hSine 2
    have hcos := cos_two_mul (φ/2)
    rw [show 2*(φ/2)=φ by ring] at hcos
    have h' : 2*(1/(2*S))^2≤1-cos φ := by nlinarith only [h,hcos,sin_sq_add_cos_sq (φ/2)]
    convert h' using 1
    field_simp [hS.ne']
  have hε : ε≤1/2 := by
    unfold ε epsilon
    change (1/4-β^2)/(4*S^2)≤1/2
    apply (div_le_iff₀ (by positivity : 0<4*S^2)).2
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/4) hS₀ 2
    nlinarith only [h,sq_nonneg β]
  have hGap : c/N^2≤1-y := by
    rw [show y=(1-ε)*cos φ+ε from appendix_shiftedNodes_value_cos hβ _,
      show 1-((1-ε)*cos φ+ε)=(1-ε)*(1-cos φ) by ring]
    have hden : 4*S^2≤4*B^2*N^2 := by
      have h := pow_le_pow_left₀ hS.le hSU 2
      rw [mul_pow] at h
      nlinarith only [h]
    calc
      _ = 1/(4*B^2*N^2) := by unfold c; ring
      _ ≤ 1/(4*S^2) := one_div_le_one_div_of_le (by positivity) hden
      _ = (1/2)*(1/(2*S^2)) := by ring
      _ ≤ _ := mul_le_mul (by linarith only [hε] : (1/2:ℝ)≤1-ε) hCos (by positivity) (by linarith only [hε])
  have hClose : |z-y|≤D/N^5 := by
    have h := hShift n 0
    change |N^4*(z-y)|≤D/N at h
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤N^4)] at h
    apply (le_div_iff₀ (by positivity : 0<N^5)).2
    have hh := (le_div_iff₀ hN).1 h
    rwa [show N^4 * |z-y| * N=|z-y| * N^5 by ring] at hh
  have hy : 0<1-y := (div_pos hc (sq_pos_of_pos hN)).trans_le hGap
  refine ⟨hGap,hClose,?_⟩
  rw [show (1-z)/(1-y)-1=-(z-y)/(1-y) by field_simp [hy.ne']; ring,
    abs_div,abs_neg,abs_of_pos hy]
  exact (div_le_div₀ (by positivity) hClose (by positivity) hGap).trans_eq
    (by field_simp [hc.ne',hN.ne'])


open Real in
theorem groundTransfer_mul_error {N C D x y : ℝ} (hN : 1≤N)
    (hC : 0≤C) (hD : 0≤D) (hx : |x-1|≤C/N) (hy : |y-1|≤D/N) :
    |x*y-1|≤(C*(1+D)+D)/N := by
  have hy' : |y|≤1+D := calc
    _ = |(y-1)+1| := by ring_nf
    _ ≤ |y-1|+|1| := abs_add_le _ _
    _ ≤ D+1 := by
      rw [abs_one]
      exact add_le_add (hy.trans (div_le_self hD hN)) le_rfl
    _ = _ := by ring
  rw [show x*y-1=(x-1)*y+(y-1) by ring]
  calc
    _ ≤ |(x-1)*y|+|y-1| := abs_add_le _ _
    _ ≤ (C/N)*(1+D)+D/N := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul hx hy' (abs_nonneg _) (by positivity)) hy
    _ = _ := by ring

open Real in
private theorem groundTransfer_linear_error_of_square {x : ℝ} (hx : 0≤x) :
    |x-1|≤|x^2-1| := by
  rw [show x^2-1=(x-1)*(x+1) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤x+1)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)

open PersymmetricExtremals.Chains PersymmetricExtremals.Finite in
private theorem groundTransfer_link_pos {n : ℕ} (J : Jacobi (n+1))
    (hJ : J.Irreducible) (k : Fin n) : 0<J.matrix k.castSucc k.succ := by
  have h := groundState_edgeConductance_pos J hJ k
  unfold edgeConductance at h
  by_contra! hNeg
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hNeg (groundState_pos J hJ k.castSucc).le)
    (groundState_pos J hJ k.succ).le)) h

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
def groundTransfer_coupling_input {β : ℝ} (hβ : -1<β) : Prop :=
  ∃ A > (0:ℝ), ∀ n : ℕ, ∀ k : Fin n,
    let J₀ := shiftedModel hβ n
    let Jₛ := (persymmetricJacobi β hβ n).val
    |(Jₛ.matrix k.castSucc k.succ/J₀.matrix k.castSucc k.succ)^2-1|≤A/((n:ℝ)+1)

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel Real Set in
/-- Resistance comparison for the concrete chains. Its only external inputs
  are the relative Christoffel and coupling estimates from the preceding steps. -/
theorem groundTransfer_form_of_A14_and_couplings {β : ℝ} (hβ : -1<β)
    (hA14 : groundTransfer_A14_input hβ) (hCoupling : groundTransfer_coupling_input hβ) :
    ∃ c D C : ℝ, 0<c ∧ 0<D ∧ 0<C ∧ ∀ n : ℕ,
      let N := (n:ℝ)+1
      let J₀ := shiftedModel hβ n
      let Jₛ := (persymmetricJacobi β hβ n).val
      let u₀ := groundState J₀ (shiftedModelFiber hβ n).property.1
      let uₛ := groundState Jₛ (persymmetricJacobi β hβ n).property.1
      let y := (shiftedNodes hβ n).value 0
      let z := (articleNodes β hβ (n+1)).value 0
      topEigenvalue J₀=y ∧ topEigenvalue Jₛ=z ∧
      c/N^2≤1-y ∧ |z-y|≤D/N^5 ∧
      |(1-topEigenvalue Jₛ)/(1-topEigenvalue J₀)-1|≤(D/c)/N^3 ∧
      (∀ i, |groundConductance Jₛ uₛ i/groundConductance J₀ u₀ i-1|≤C/N) ∧
      (∀ k, |edgeConductance Jₛ uₛ k/edgeConductance J₀ u₀ k-1|≤C/N) ∧
      (∀ i, |(uₛ i)^2/(u₀ i)^2-1|≤C/N) ∧
      ∀ i, |Jₛ.green i i/J₀.green i i-1|≤C/N := by
  obtain ⟨a,ha,hLink⟩ := hCoupling
  obtain ⟨b,hb,hState⟩ := groundTransfer_state_of_A14 hβ hA14
  obtain ⟨c,D,hc,hD,hGap⟩ := groundTransfer_top_gap hβ
  let g := (D/c)*(1+b)+b
  let q := (a*(1+b)+b)*(1+b)+b
  let R := g+q+b
  have hg : 0<g := by unfold g; positivity
  have hq : 0<q := by unfold q; positivity
  have hR : 0<R := by unfold R; positivity
  let J₀ (n : ℕ) := shiftedModel hβ n
  let Jₛ (n : ℕ) := (persymmetricJacobi β hβ n).val
  let f (n : ℕ) (i : Fin (n+1)) := (Jₛ n).green i i/(J₀ n).green i i-1
  have hTop (n : ℕ) :
      topEigenvalue (J₀ n)=(shiftedNodes hβ n).value 0 ∧
      topEigenvalue (Jₛ n)=(articleNodes β hβ (n+1)).value 0 := by
    obtain ⟨_,_,h₀,hₛ⟩ := groundTransfer_actual_models hβ n
    exact ⟨h₀.symm,hₛ.symm⟩
  have hCoeff (n : ℕ) :
      let N := (n:ℝ)+1
      let U₀ := groundState (J₀ n) (shiftedModelFiber hβ n).property.1
      let Uₛ := groundState (Jₛ n) (persymmetricJacobi β hβ n).property.1
      (∀ i, |groundConductance (Jₛ n) Uₛ i/groundConductance (J₀ n) U₀ i-1|≤R/N) ∧
      (∀ k, |edgeConductance (Jₛ n) Uₛ k/edgeConductance (J₀ n) U₀ k-1|≤R/N) ∧
      (∀ i, |(Uₛ i)^2/(U₀ i)^2-1|≤R/N) := by
    intro N U₀ Uₛ
    have hN₁ : 1≤N := by unfold N; linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hN : 0<N := zero_lt_one.trans_le hN₁
    have hG : |(1-topEigenvalue (Jₛ n))/(1-topEigenvalue (J₀ n))-1|≤(D/c)/N := by
      rw [(hTop n).1,(hTop n).2]
      refine (hGap n).2.2.trans (div_le_div_of_nonneg_left (by positivity) hN ?_)
      have h := pow_le_pow_left₀ (show 0≤(1:ℝ) by norm_num) hN₁ 2
      have h' := mul_le_mul_of_nonneg_right h hN.le
      nlinarith only [h']
    have hU (i : Fin (n+1)) : |(Uₛ i)^2/(U₀ i)^2-1|≤b/N := (hState n).2.1 i
    have hU' (i : Fin (n+1)) : |Uₛ i/U₀ i-1|≤b/N := by
      have H := groundTransfer_linear_error_of_square
        (div_nonneg (groundState_pos _ _ i).le (groundState_pos _ _ i).le : 0≤Uₛ i/U₀ i)
      rw [div_pow] at H
      exact H.trans (hU i)
    have hL (k : Fin n) : |(Jₛ n).matrix k.castSucc k.succ/(J₀ n).matrix k.castSucc k.succ-1|≤a/N := by
      have h₀ := groundTransfer_link_pos (J₀ n) (shiftedModelFiber hβ n).property.1 k
      have hₛ := groundTransfer_link_pos (Jₛ n) (persymmetricJacobi β hβ n).property.1 k
      exact (groundTransfer_linear_error_of_square (div_nonneg hₛ.le h₀.le)).trans (hLink n k)
    have hLeG : g≤R := by unfold R; linarith only [hb,hq]
    have hLeQ : q≤R := by unfold R; linarith only [hb,hg]
    have hLeU : b≤R := by unfold R; linarith only [hq,hg]
    refine ⟨?_,?_,fun i => (hU i).trans (div_le_div_of_nonneg_right hLeU hN.le)⟩
    · intro i
      have hId : groundConductance (Jₛ n) Uₛ i/groundConductance (J₀ n) U₀ i=
          ((1-topEigenvalue (Jₛ n))/(1-topEigenvalue (J₀ n)))*((Uₛ i)^2/(U₀ i)^2) := by
        simp only [groundConductance,div_eq_mul_inv,mul_inv]
        ring
      rw [hId]
      exact (groundTransfer_mul_error hN₁ (by positivity : 0≤D/c) hb.le hG (hU i)).trans
        (div_le_div_of_nonneg_right hLeG hN.le)
    · intro k
      have hId : edgeConductance (Jₛ n) Uₛ k/edgeConductance (J₀ n) U₀ k=
          (((Jₛ n).matrix k.castSucc k.succ/(J₀ n).matrix k.castSucc k.succ)*
            (Uₛ k.castSucc/U₀ k.castSucc))*(Uₛ k.succ/U₀ k.succ) := by
        simp only [edgeConductance,div_eq_mul_inv,mul_inv]
        ring
      rw [hId]
      have hA := groundTransfer_mul_error hN₁ ha.le hb.le (hL k) (hU' k.castSucc)
      have hB := groundTransfer_mul_error hN₁ (by positivity : 0≤a*(1+b)+b) hb.le hA (hU' k.succ)
      exact hB.trans (div_le_div_of_nonneg_right hLeQ hN.le)
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (2*R)
  have hGreen (n : ℕ) (hn : n₀≤n) (i : Fin (n+1)) : |f n i|≤(4*R)/((n:ℝ)+1) := by
    let N := (n:ℝ)+1
    let τ := R/N
    have hNp : 0<N := by unfold N; positivity
    have hτ : 0≤τ := div_nonneg hR.le hNp.le
    have hτ₁ : τ≤1/2 := (div_le_iff₀ hNp).2 (by
      have h := hn₀.trans (by exact_mod_cast hn : (n₀:ℝ)≤n)
      unfold N
      linarith only [h])
    have hSpec₀ : ∀ z ∈ spectrum ℝ (J₀ n).matrix,z<1 := by
      change ∀ z ∈ spectrum ℝ (shiftedModel hβ n).matrix,z<1
      rw [shiftedModel_spectrum hβ]
      rintro _ ⟨k,rfl⟩
      exact shiftedNode_lt_one hβ k
    have hSpecₛ : ∀ z ∈ spectrum ℝ (Jₛ n).matrix,z<1 := by
      let Jc : closedFiber β hβ (n+1) := ⟨Jₛ n,(persymmetricJacobi β hβ n).property.2⟩
      change ∀ z ∈ spectrum ℝ Jc.val.matrix,z<1
      rw [closedFiber_spectrum hβ Jc]
      rintro _ ⟨k,rfl⟩
      exact (articleNodes_interval hβ k).2
    have hIcc {x : ℝ} (h : |x-1|≤τ) : x∈Icc (1-τ) (1+τ) :=
      ⟨by linarith only [(abs_le.1 h).1],by linarith only [(abs_le.1 h).2]⟩
    obtain ⟨hG,hQ,hU⟩ := hCoeff n
    have h := groundTransfer_network_comparison (J₀ n) (Jₛ n) (shiftedModelFiber hβ n).property.1
      (persymmetricJacobi β hβ n).property.1 hSpec₀ hSpecₛ i τ hτ
      (hτ₁.trans_lt (by norm_num)) (fun j => hIcc (hG j)) (fun k => hIcc (hQ k)) (hIcc (hU i))
    refine h.trans ?_
    calc
      _ ≤ 2*τ/(1/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hτ₁])
      _ = _ := by unfold τ; ring
  obtain ⟨K,hK,hB⟩ := groundTransfer_absorb_small f n₀ (show 0<4*R by positivity) hGreen
  let C := K+R
  have hC : 0<C := by unfold C; positivity
  refine ⟨c,D,C,hc,hD,hC,?_⟩
  intro n N L₀ Lₛ u₀ uₛ y z
  have hN : 0<N := by unfold N; positivity
  obtain ⟨h₀,hₛ⟩ := hTop n
  obtain ⟨hGap₀,hClose,hGapRel⟩ := hGap n
  obtain ⟨hG,hQ,hU⟩ := hCoeff n
  have hRC := div_le_div_of_nonneg_right (le_add_of_nonneg_left hK.le : R≤K+R) hN.le
  have hKC := div_le_div_of_nonneg_right (le_add_of_nonneg_right hR.le : K≤K+R) hN.le
  refine ⟨h₀,hₛ,hGap₀,hClose,?_,fun i => (hG i).trans hRC,fun k => (hQ k).trans hRC,
    fun i => (hU i).trans hRC,fun i => (hB n i).trans hKC⟩
  rw [h₀,hₛ]
  exact hGapRel


open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
theorem groundTransfer_actual_A14 {β : ℝ} (hβ : -1<β) :
    groundTransfer_A14_input hβ := by
  obtain ⟨C,hC,h⟩ := appendix_christoffel_comparison hβ
  exact ⟨C,hC,fun n m hm hb => h n m hm hb⟩

open PersymmetricExtremals.Chains PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
private theorem groundTransfer_link_entry {n : ℕ} (J : Jacobi (n+1)) (k : Fin n) :
    J.matrix k.castSucc k.succ=recurrenceLink J (k.val+1) := by
  have hNe : k.castSucc≠k.succ := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
  unfold Chains.Jacobi.matrix
  rw [Operators.JacobiData.matrix_apply,ite_eq_right hNe,ite_eq_left (show k.castSucc.val+1=k.succ.val from rfl),
    Nat.zero_add,recurrenceLink_succ]
  rfl

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
theorem groundTransfer_actual_couplings {β : ℝ} (hβ : -1<β) :
    groundTransfer_coupling_input hβ := by
  obtain ⟨C,hC,h⟩ := appendix_coupling_ratios hβ
  refine ⟨C,hC,?_⟩
  intro n k
  obtain ⟨h₀,h₁,_,_⟩ := groundTransfer_actual_models hβ n
  have hr := ((h n).2 (k.val+1) (Nat.succ_pos _) (by omega)).2.1
  rw [h₀,h₁] at hr
  simpa only [groundTransfer_link_entry] using hr

open PersymmetricExtremals.Finite.CosineModel in
/-- The Green diagonal of the persymmetric matrix against the shifted
  cosine model, with relative error `O(1/n)` at every vertex. -/
theorem appendix_green_transfer {β : ℝ} (hβ : -1<β) :
    ∃ C>0, ∀ n : ℕ, ∀ i : Fin (n+1),
      |(persymmetricJacobi β hβ n).val.green i i/(shiftedModel hβ n).green i i-1|≤C/((n:ℝ)+1) := by
  obtain ⟨_,_,C,_,_,hC,h⟩ := groundTransfer_form_of_A14_and_couplings hβ (groundTransfer_actual_A14 hβ)
    (groundTransfer_actual_couplings hβ)
  exact ⟨C,hC,fun n => (h n).2.2.2.2.2.2.2.2⟩

end

end PersymmetricExtremals
