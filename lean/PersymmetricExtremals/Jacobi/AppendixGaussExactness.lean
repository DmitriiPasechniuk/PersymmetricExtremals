import PersymmetricExtremals.Finite.Article
import PersymmetricExtremals.Jacobi.ClassicalEquation

namespace PersymmetricExtremals

open Real Set MeasureTheory Polynomial Filter
noncomputable section

/-- The unshifted Jacobi weight times a polynomial is integrable at both ends. -/
theorem appendix_jacobi_integrable {a b : ℝ} (ha : -1<a) (hb : -1<b) (p : ℝ[X]) :
    IntervalIntegrable (fun x : ℝ => (1-x)^a*(1+x)^b*p.eval x) volume (-1) 1 := by
  let g (x : ℝ) := (2:ℝ)^a*(2:ℝ)^b*(Jacobi.weight a b x*p.eval (1-2*x))
  have hg : IntervalIntegrable g volume 0 1 := by
    have H := Jacobi.weight_mul_integrable ha hb (by fun_prop : Continuous (fun x : ℝ => p.eval (1-2*x)))
    exact H.const_mul _
  have H := ((hg.comp_sub_left (1/2)).symm).comp_mul_left (c := (1/2:ℝ))
  have hFit : IntervalIntegrable (fun x : ℝ => g (1/2-(1/2)*x)) volume (-1) 1 := by
    convert H using 1 <;> norm_num
  apply hFit.congr_uIoo
  intro x hx
  rw [uIoo_of_le (by norm_num : (-1:ℝ)≤1)] at hx
  dsimp only [g,Jacobi.weight]
  have hL : 0≤1/2-(1/2)*x := by linarith only [hx.2]
  have hR : 0≤1-(1/2-(1/2)*x) := by linarith only [hx.1]
  rw [show 1-x=2*(1/2-(1/2)*x) by ring,show 1+x=2*(1-(1/2-(1/2)*x)) by ring,
    mul_rpow (by norm_num : (0:ℝ)≤2) hL,mul_rpow (by norm_num : (0:ℝ)≤2) hR,
    show 1-2*(1/2-(1/2)*x)=x by ring]
  ring

/-- The exact Jacobi integral on real polynomials. -/
def appendixJacobiIntegral {a b : ℝ} (ha : -1<a) (hb : -1<b) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in (-1:ℝ)..1, (1-x)^a*(1+x)^b*p.eval x
  map_add' p q := by
    simp_rw [eval_add,mul_add]
    exact intervalIntegral.integral_add (appendix_jacobi_integrable ha hb p)
      (appendix_jacobi_integrable ha hb q)
  map_smul' c p := by
    simp only [eval_smul,smul_eq_mul,RingHom.id_apply]
    rw [show (fun x : ℝ => (1-x)^a*(1+x)^b*(c*p.eval x))=
      (fun x : ℝ => c*((1-x)^a*(1+x)^b*p.eval x)) by funext; ring,
      intervalIntegral.integral_const_mul]

/-- The normalized polynomial taking value one at one comparison node and zero at the rest. -/
def appendixNodalBasis {n : ℕ} (S : Finite.Nodes (n+1)) (i : Fin (n+1)) : ℝ[X] :=
  C ((∏ j ∈ Finset.univ.erase i, (S.value i-S.value j))⁻¹) *
    ∏ j ∈ Finset.univ.erase i, (X-C (S.value j))

theorem appendix_nodal_basis_eval {n : ℕ} (S : Finite.Nodes (n+1)) (i j : Fin (n+1)) :
    (appendixNodalBasis S i).eval (S.value j)=if i=j then 1 else 0 := by
  classical
  simp only [appendixNodalBasis,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  by_cases hij : i=j
  · subst j
    have hn : (∏ k ∈ Finset.univ.erase i, (S.value i-S.value k))≠0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (S.strictAnti.injective h).symm)
    rw [ite_eq_left rfl,inv_mul_cancel₀ hn]
  · have hZero : (∏ k ∈ Finset.univ.erase i, (S.value j-S.value k))=0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩) (sub_self _)
    rw [ite_eq_right hij,hZero,mul_zero]

private theorem appendix_natDegree_C_mul_le (a : ℝ) (q : ℝ[X]) :
    (C a*q).natDegree≤q.natDegree := by
  by_cases h : a=0
  · simp [h]
  · rw [natDegree_C_mul h]

theorem appendix_nodal_basis_degree {n : ℕ} (S : Finite.Nodes (n+1)) (i : Fin (n+1)) :
    (appendixNodalBasis S i).natDegree≤n := by
  unfold appendixNodalBasis
  have hDeg :
      (∏ j ∈ Finset.univ.erase i, (X-C (S.value j))).natDegree=n := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (S.value j)]
    simp only [natDegree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one]
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
      Nat.add_sub_cancel]
    rfl
  exact (appendix_natDegree_C_mul_le _ _).trans hDeg.le

private theorem appendix_interpolate_eq {n : ℕ} (S : Finite.Nodes (n+1)) (r : ℝ[X])
    (hr : r.natDegree<n+1) (f : Fin (n+1)→ℝ) (hf : ∀ i, r.eval (S.value i)=f i) :
    r=∑ i : Fin (n+1), C (f i)*appendixNodalBasis S i := by
  classical
  let q := ∑ i : Fin (n+1), C (f i)*appendixNodalBasis S i
  have hQ : q.natDegree≤n := by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le ?_)
    exact fun i _ => (appendix_natDegree_C_mul_le _ _).trans (appendix_nodal_basis_degree S i)
  have hEval (i : Fin (n+1)) : q.eval (S.value i)=f i := by
    dsimp only [q]
    simp only [eval_finsetSum,eval_mul,eval_C,appendix_nodal_basis_eval]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl,mul_one]
    · exact fun j _ hj => by rw [ite_eq_right hj,mul_zero]
    · simp only [Finset.mem_univ,not_true_eq_false,IsEmpty.forall_iff]
  have hd : S.polynomial∣r-q := by
    apply Finset.prod_dvd_of_coprime
    · exact fun i _ j _ hij => pairwise_coprime_X_sub_C S.strictAnti.injective hij
    · intro i hi
      apply dvd_iff_isRoot.mpr
      change (r-q).eval (S.value i)=0
      rw [eval_sub,hEval i,hf i,sub_self]
  by_contra! hne
  have H := natDegree_le_of_dvd hd (sub_ne_zero.mpr hne)
  rw [S.natDegree] at H
  have hUp := (natDegree_sub_le r q).trans (max_le (Nat.le_of_lt_succ hr) hQ)
  omega

/-- The Gaussian weights of the Jacobi roots, obtained by exact integration of the nodal basis. -/
def appendixGaussJacobiWeight {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1)) : ℝ :=
  appendixJacobiIntegral (a := -1/2) (by norm_num) hβ
    (appendixNodalBasis (articleNodes β hβ (n+1)) i)

/-- Exact Gauss–Jacobi quadrature in the article's parameter range. -/
theorem gauss_jacobi_exactness {β : ℝ} (hβ : -1<β) (n : ℕ) (p : ℝ[X])
    (hp : p.natDegree<2*(n+1)) :
    (∫ x in (-1:ℝ)..1, (1-x)^(-1/2:ℝ)*(1+x)^β*p.eval x)=
      ∑ i : Fin (n+1), appendixGaussJacobiWeight hβ i*p.eval ((articleNodes β hβ (n+1)).value i) := by
  let S := articleNodes β hβ (n+1)
  let P := Jacobi.classical (-1/2) β (n+1)
  let hhalf : (-1:ℝ)< -1/2 := by norm_num
  let I := appendixJacobiIntegral hhalf hβ
  let r := p %ₘ S.polynomial
  let q := p /ₘ S.polynomial
  have hM : S.polynomial.Monic := S.monic
  have hDeg : S.polynomial.natDegree=n+1 := S.natDegree
  have hOne : S.polynomial≠1 := by
    intro h; rw [h,natDegree_one] at hDeg; omega
  have hr : r.natDegree<n+1 := by
    have H := natDegree_modByMonic_lt p hM hOne
    rwa [hDeg] at H
  have hq : q.natDegree<n+1 := by rw [natDegree_divByMonic p hM,hDeg]; omega
  have hDecomp : r+S.polynomial*q=p := modByMonic_add_div p S.polynomial
  have hClass : P=C P.leadingCoeff*S.polynomial := Jacobi.classical_eq_nodes_polynomial hhalf hβ (n+1)
  have hPN : P≠0 := by
    intro hZ
    have H := Jacobi.classical_natDegree hhalf hβ (n+1)
    change P.natDegree=n+1 at H
    rw [hZ,natDegree_zero] at H
    omega
  have hLead : P.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hPN
  have hOrth : I (P*q)=0 := by
    change (∫ x in (-1:ℝ)..1, (1-x)^(-1/2:ℝ)*(1+x)^β*(P*q).eval x)=0
    rw [show (fun x : ℝ => (1-x)^(-1/2:ℝ)*(1+x)^β*(P*q).eval x)=
      (fun x : ℝ => (1-x)^(-1/2:ℝ)*(1+x)^β*(P.eval x*q.eval x)) by funext; rw [eval_mul]]
    exact Jacobi.classical_orthogonal hhalf hβ hq
  have hO : I (S.polynomial*q)=0 := by
    rw [hClass,mul_assoc,← smul_eq_C_mul,map_smul,smul_eq_mul] at hOrth
    exact (mul_eq_zero.mp hOrth).resolve_left hLead
  have hF (i : Fin (n+1)) : r.eval (S.value i)=p.eval (S.value i) := by
    have hRoot : S.polynomial.eval (S.value i)=0 := by
      simp only [Finite.Nodes.polynomial,eval_prod,eval_sub,eval_X,eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have H := congrArg (eval (S.value i)) hDecomp
    simpa only [eval_add,eval_mul,hRoot,zero_mul,add_zero] using H
  have hInt : r=∑ i : Fin (n+1), C (p.eval (S.value i))*appendixNodalBasis S i :=
    appendix_interpolate_eq S r hr (fun i => p.eval (S.value i)) hF
  change I p=_
  calc
    I p = I r := by rw [← hDecomp,map_add,hO,add_zero]
    _ = _ := by
      rw [hInt,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
      rfl

private theorem appendix_jacobi_integral_pos {a b : ℝ} (ha : -1<a) (hb : -1<b)
    {p : ℝ[X]} (hp : p≠0) (hpos : ∀ t∈Ioo (-1:ℝ) 1, 0≤p.eval t) :
    0<∫ t in (-1:ℝ)..1, (1-t)^a*(1+t)^b*p.eval t := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),integral_Ioc_eq_integral_Ioo]
  let μ := volume.restrict (Ioo (-1:ℝ) 1)
  let f (t : ℝ) := (1-t)^a*(1+t)^b*p.eval t
  change 0<∫ t, f t ∂μ
  have hi : Integrable f μ := (appendix_jacobi_integrable ha hb p).1.mono_set Ioo_subset_Ioc_self
  have hmem : ∀ᵐ t ∂μ, t∈Ioo (-1:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hW (t : ℝ) (ht : t∈Ioo (-1:ℝ) 1) : 0<(1-t)^a*(1+t)^b :=
    mul_pos (rpow_pos_of_pos (sub_pos.mpr ht.2) _) (rpow_pos_of_pos (by linarith only [ht.1]) _)
  have hnon : 0≤ᵐ[μ] f := by
    filter_upwards [hmem] with t ht
    exact mul_nonneg (hW t ht).le (hpos t ht)
  have hroot : ∀ᵐ t ∂μ, p.eval t≠0 := (p.finite_setOfPred_isRoot hp).countable.ae_notMem μ
  apply lt_of_le_of_ne (integral_nonneg_of_ae hnon)
  intro hz
  have hz₀ := (integral_eq_zero_iff_of_nonneg_ae hnon hi).mp hz.symm
  have hfalse : ∀ᵐ t ∂μ, False := by
    filter_upwards [hmem,hroot,hz₀] with t ht hn he
    exact (mul_pos (hW t ht) (lt_of_le_of_ne (hpos t ht) hn.symm)).ne' he
  have hμ : μ=0 := by simpa only [Filter.eventually_false_iff_eq_bot,ae_eq_bot] using hfalse
  have h := congrArg (fun ν : Measure ℝ => ν univ) hμ
  norm_num [μ] at h

/-- The exact quadrature weights are positive and are squared norms of the nodal polynomials. -/
theorem appendix_gauss_jacobi_weight_square {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1)) :
    let S := articleNodes β hβ (n+1)
    let P := appendixNodalBasis S i
    0<appendixGaussJacobiWeight hβ i ∧
      appendixGaussJacobiWeight hβ i=
        ∫ t in (-1:ℝ)..1, (1-t)^(-1/2:ℝ)*(1+t)^β*(P.eval t)^2 := by
  let S := articleNodes β hβ (n+1)
  let P := appendixNodalBasis S i
  have hP : P≠0 := by
    intro h
    have H := appendix_nodal_basis_eval S i i
    change P.eval (S.value i)=(if i=i then 1 else 0) at H
    rw [h,eval_zero,ite_eq_left rfl] at H
    exact zero_ne_one H
  have hD : (P^2).natDegree<2*(n+1) := by
    rw [natDegree_pow]
    have H := appendix_nodal_basis_degree S i
    change P.natDegree≤n at H
    omega
  have hInt := gauss_jacobi_exactness hβ n (P^2) hD
  simp only [eval_pow] at hInt
  rw [Finset.sum_eq_single i] at hInt
  · have H := appendix_nodal_basis_eval S i i
    change P.eval ((articleNodes β hβ (n+1)).value i)=(if i=i then 1 else 0) at H
    rw [H,ite_eq_left rfl,one_pow,mul_one] at hInt
    have hPos := appendix_jacobi_integral_pos (by norm_num : (-1:ℝ)< -1/2) hβ
      (pow_ne_zero 2 hP) (fun t _ => by rw [eval_pow]; exact sq_nonneg _)
    simp only [eval_pow] at hPos
    exact ⟨hInt ▸ hPos,hInt.symm⟩
  · intro j _ hj
    have H := appendix_nodal_basis_eval S i j
    change P.eval ((articleNodes β hβ (n+1)).value j)=(if i=j then 1 else 0) at H
    rw [H,ite_eq_right hj.symm,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
  · simp only [Finset.mem_univ,not_true_eq_false,IsEmpty.forall_iff]

end
end PersymmetricExtremals
