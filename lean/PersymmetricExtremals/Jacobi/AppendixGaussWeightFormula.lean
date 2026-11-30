import PersymmetricExtremals.Jacobi.AppendixGaussExactness

namespace PersymmetricExtremals

open Real Set MeasureTheory Polynomial
noncomputable section

private def jacobiFlux (a b x : ℝ) :=
  (1-x)^(a+1)*(1+x)^(b+1)

private theorem jacobi_flux_properties {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    Continuous (jacobiFlux a b) ∧ jacobiFlux a b (-1)=0 ∧ jacobiFlux a b 1=0 := by
  have ha' : 0<a+1 := by linarith only [ha]
  have hb' : 0<b+1 := by linarith only [hb]
  refine ⟨((continuous_rpow_const ha'.le).comp (continuous_const.sub continuous_id)).mul
    ((continuous_rpow_const hb'.le).comp (continuous_const.add continuous_id)),?_,?_⟩
  · simp only [jacobiFlux,add_neg_cancel,zero_rpow hb'.ne',mul_zero]
  · simp only [jacobiFlux,sub_self,zero_rpow ha'.ne',zero_mul]

private theorem jacobi_flux_value (a b : ℝ) {x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) :
    jacobiFlux a b x=(1-x^2)*((1-x)^a*(1+x)^b) := by
  have hp : 0<1+x := by linarith only [hx.1]
  rw [jacobiFlux,rpow_add_one (sub_pos.mpr hx.2).ne',rpow_add_one hp.ne']
  ring

private theorem jacobi_flux_hasDerivAt (a b : ℝ) {x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) :
    HasDerivAt (jacobiFlux a b) ((b-a-(a+b+2)*x)*((1-x)^a*(1+x)^b)) x := by
  have h₀ : 0<1-x := sub_pos.mpr hx.2
  have h₁ : 0<1+x := by linarith only [hx.1]
  have hd₀ := (Real.hasDerivAt_rpow_const (p := a+1) (Or.inl h₀.ne')).comp x
    ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
  have hd₁ := (Real.hasDerivAt_rpow_const (p := b+1) (Or.inl h₁.ne')).comp x
    ((hasDerivAt_const x 1).add (hasDerivAt_id x))
  convert hd₀.mul hd₁ using 1
  · rfl
  · simp only [Function.comp_apply,add_sub_cancel_right,zero_sub,zero_add,mul_neg_one,mul_one]
    rw [rpow_add_one h₀.ne',rpow_add_one h₁.ne']
    ring

private def jacobiFluxDerivative (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (C (b-a)-C (a+b+2)*X)*p+(1-X^2)*p.derivative

private theorem jacobi_flux_derivative_degree (a b : ℝ) (p : ℝ[X]) :
    (jacobiFluxDerivative a b p).natDegree≤p.natDegree+1 := by
  have h₁ : (C (b-a)-C (a+b+2)*X : ℝ[X]).natDegree≤1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_mul_le ..).trans (by simp)
  have h₂ : (1-X^2 : ℝ[X]).natDegree≤2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;> simp
  have h₃ : p.derivative.natDegree≤p.natDegree-1 := natDegree_derivative_le p
  unfold jacobiFluxDerivative
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_mul_le ..).trans (by omega)
  · by_cases hp : p.natDegree=0
    · have h := eq_C_of_natDegree_eq_zero hp
      rw [h, derivative_C,mul_zero,natDegree_zero]
      omega
    · exact (natDegree_mul_le ..).trans (by omega)

/-- The derivative of the vanishing Jacobi flux has zero integral. -/
private theorem jacobi_flux_integration {a b : ℝ} (ha : -1<a) (hb : -1<b)
    (p q : ℝ[X]) :
    appendixJacobiIntegral ha hb (((1-X^2)*p.derivative)*q+p*jacobiFluxDerivative a b q)=0 := by
  let P := ((1-X^2)*p.derivative)*q+p*jacobiFluxDerivative a b q
  let F (x : ℝ) := jacobiFlux a b x*(p.eval x*q.eval x)
  obtain ⟨hC,hL,hR⟩ := jacobi_flux_properties ha hb
  have hF : Continuous F := hC.mul (p.continuous.mul q.continuous)
  have hd (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) :
      HasDerivAt F ((1-x)^a*(1+x)^b*P.eval x) x := by
    convert (jacobi_flux_hasDerivAt a b hx).mul ((p.hasDerivAt x).mul (q.hasDerivAt x)) using 1
    dsimp only [P,jacobiFluxDerivative]
    simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_one,eval_X,eval_C,Pi.mul_apply]
    rw [jacobi_flux_value a b hx]
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1:ℝ)≤1) hF.continuousOn hd (appendix_jacobi_integrable ha hb P)
  change (∫ x in (-1:ℝ)..1, (1-x)^a*(1+x)^b*P.eval x)=0
  simpa only [F,hL,hR,zero_mul,sub_self] using hI

private theorem jacobi_integral_mul_zero {a b : ℝ} (ha : -1<a) (hb : -1<b) {N : ℕ}
    (q : ℝ[X]) (hq : q.natDegree<N) :
    appendixJacobiIntegral ha hb (Jacobi.classical a b N*q)=0 := by
  change (∫ x in (-1:ℝ)..1, (1-x)^a*(1+x)^b*(Jacobi.classical a b N*q).eval x)=0
  simp only [eval_mul]
  exact Jacobi.classical_orthogonal ha hb hq

/-- The lowering polynomial has slower growth at infinity than either summand alone. -/
private def jacobiLowering (N : ℕ) (p : ℝ[X]) :=
  (1-X^2)*p.derivative+C (N:ℝ)*X*p

private theorem jacobi_lowering_degree {N : ℕ} (hN : 0<N) {p : ℝ[X]} (hp : p.natDegree=N) :
    (jacobiLowering N p).natDegree≤N := by
  have hd : p.derivative.natDegree≤N-1 := hp ▸ natDegree_derivative_le p
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have he : jacobiLowering N p=p.derivative-X^2*p.derivative+C (N:ℝ)*(X*p) := by
    unfold jacobiLowering
    ring
  rw [he,coeff_add,coeff_sub,coeff_X_pow_mul',coeff_C_mul,show X*p=X^1*p by rw [pow_one],coeff_X_pow_mul']
  rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  rw [coeff_eq_zero_of_natDegree_lt (show p.derivative.natDegree<k from by omega),coeff_derivative]
  have hk' : k-2+1=k-1 := by omega
  rw [hk']
  by_cases h : k=N+1
  · subst k
    rw [Nat.add_sub_cancel]
    have hNat : (N+1-2)+1=N := by omega
    have hReal : ((N+1-2:ℕ):ℝ)+1=(N:ℝ) := by exact_mod_cast hNat
    rw [hReal]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree<k-1 from by omega)]
    ring

private theorem jacobi_lowering_orthogonal {a b : ℝ} (ha : -1<a) (hb : -1<b)
    {n : ℕ} (q : ℝ[X]) (hq : q.natDegree<n) :
    appendixJacobiIntegral ha hb (jacobiLowering (n+1) (Jacobi.classical a b (n+1))*q)=0 := by
  let I := appendixJacobiIntegral ha hb
  let p := Jacobi.classical a b (n+1)
  let P := (1-X^2)*p.derivative
  let r := jacobiFluxDerivative a b q
  have hR : r.natDegree<n+1 := (jacobi_flux_derivative_degree a b q).trans_lt (by omega)
  have hI := jacobi_flux_integration ha hb p q
  change I (P*q+p*r)=0 at hI
  rw [map_add,jacobi_integral_mul_zero ha hb r hR,add_zero] at hI
  have hDeg : (X*q).natDegree<n+1 := (natDegree_mul_le ..).trans_lt (by rw [natDegree_X]; omega)
  have hXp : I (C ((n+1:ℕ):ℝ)*X*p*q)=0 := by
    rw [show C ((n+1:ℕ):ℝ)*X*p*q=((n+1:ℕ):ℝ) • (p*(X*q)) by rw [smul_eq_C_mul]; ring,
      map_smul,jacobi_integral_mul_zero ha hb _ hDeg,smul_zero]
  change I ((P+C ((n+1:ℕ):ℝ)*X*p)*q)=0
  rw [add_mul,map_add,hI,hXp,add_zero]

private theorem appendix_nodal_basis_coefficient {β : ℝ} (hβ : -1<β) {n : ℕ}
    (i : Fin (n+1)) :
    let S := articleNodes β hβ (n+1)
    let P := Jacobi.classical (-1/2) β (n+1)
    (appendixNodalBasis S i).coeff n=P.leadingCoeff/(P.derivative.eval (S.value i)) := by
  let S := articleNodes β hβ (n+1)
  let P := Jacobi.classical (-1/2) β (n+1)
  let A := ∏ j ∈ Finset.univ.erase i, (S.value i-S.value j)
  let Q : ℝ[X] := ∏ j ∈ Finset.univ.erase i, (X-C (S.value j))
  have hM : Q.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (S.value j)
  have hD : Q.natDegree=n := by
    dsimp only [Q]
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (S.value j)]
    simp only [natDegree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel]
    rfl
  have hPoly : S.polynomial=(X-C (S.value i))*Q :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hDer : P.derivative.eval (S.value i)=P.leadingCoeff*A := by
    have H : P=C P.leadingCoeff*S.polynomial :=
      Jacobi.classical_eq_nodes_polynomial (by norm_num) hβ (n+1)
    conv_lhs => rw [H,derivative_C_mul,hPoly,derivative_mul]
    simp only [eval_add,eval_mul,eval_C,eval_sub,eval_X,derivative_sub,derivative_X,derivative_C,
      sub_zero,one_mul,sub_self,zero_mul,add_zero]
    congr 1
    simp only [Q,A,eval_prod,eval_sub,eval_X,eval_C]
  have hNZ : P.derivative.eval (S.value i)≠0 := Jacobi.classical_simple_roots (by norm_num) hβ n i
  have hc : P.leadingCoeff≠0 := fun hz => hNZ (by rw [hDer,hz,zero_mul])
  have ha : A≠0 := fun hz => hNZ (by rw [hDer,hz,mul_zero])
  change (C A⁻¹*Q).coeff n=P.leadingCoeff/P.derivative.eval (S.value i)
  have hQ : Q.coeff n=1 := by rw [←hD,coeff_natDegree,hM]
  rw [coeff_C_mul,hQ,mul_one,hDer]
  field_simp [hc,ha]

/-- The ratio between Gauss weights and the reciprocal derivative square is constant on the roots. -/
theorem appendix_gauss_weight_exact_ratio {β : ℝ} (hβ : -1<β) (n : ℕ) :
    ∃ A > (0:ℝ), ∀ i : Fin (n+1),
      let z := (articleNodes β hβ (n+1)).value i
      let p := Jacobi.classical (-1/2) β (n+1)
      appendixGaussJacobiWeight hβ i*(1-z^2)*(p.derivative.eval z)^2=A := by
  let S := articleNodes β hβ (n+1)
  let P := Jacobi.classical (-1/2) β (n+1)
  let R := jacobiLowering (n+1) P
  let L := appendixNodalBasis S
  let I := appendixJacobiIntegral (a := -1/2) (by norm_num) hβ
  have hD : P.natDegree=n+1 := Jacobi.classical_natDegree (by norm_num) hβ (n+1)
  have hR : R.natDegree≤n+1 := jacobi_lowering_degree (Nat.succ_pos _) hD
  let f (i : Fin (n+1)) := P.derivative.eval (S.value i)
  let B (i : Fin (n+1)) := f i • L i
  have hB (i : Fin (n+1)) : (B i).natDegree≤n :=
    (natDegree_smul_le ..).trans (appendix_nodal_basis_degree S i)
  have hF (i : Fin (n+1)) : f i≠0 := Jacobi.classical_simple_roots (by norm_num) hβ n i
  have hC (i : Fin (n+1)) : (B i).coeff n=P.leadingCoeff := by
    dsimp only [B,L]
    rw [coeff_smul,smul_eq_mul,appendix_nodal_basis_coefficient]
    change f i*(P.leadingCoeff/f i)=_
    field_simp [hF i]
  have hVal (i : Fin (n+1)) :
      I (R*B i)=appendixGaussJacobiWeight hβ i*(1-(S.value i)^2)*(f i)^2 := by
    have H : (R*B i).natDegree<2*(n+1) :=
      (natDegree_mul_le ..).trans_lt (by linarith only [hR,hB i])
    change (∫ x in (-1:ℝ)..1, (1-x)^(-1/2:ℝ)*(1+x)^β*(R*B i).eval x)=_
    rw [gauss_jacobi_exactness hβ n _ H]
    change (∑ j, appendixGaussJacobiWeight hβ j*(R*B i).eval (S.value j))=_
    simp only [eval_mul,B,L,eval_smul,smul_eq_mul,appendix_nodal_basis_eval]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl,mul_one]
      have hRoot : P.eval (S.value i)=0 := (Jacobi.classical_zero_iff (by norm_num) hβ (n+1) _).mpr ⟨i,rfl⟩
      have hRE : R.eval (S.value i)=(1-(S.value i)^2)*f i := by
        simp only [R,jacobiLowering,eval_add,eval_mul,eval_sub,eval_one,eval_pow,eval_X,eval_C,
          hRoot,mul_zero,add_zero,f]
      rw [hRE]
      ring
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj),mul_zero,mul_zero,mul_zero]
    · simp
  let j : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
  let A := appendixGaussJacobiWeight hβ j*(1-(S.value j)^2)*(f j)^2
  have hA : 0<A := by
    have hW := (appendix_gauss_jacobi_weight_square hβ j).1
    obtain ⟨h₀,h₁⟩ := Jacobi.nodes_interval (by norm_num : (-1:ℝ)< -1/2) hβ j
    change -1<S.value j at h₀
    change S.value j<1 at h₁
    have hZ : 0<1-(S.value j)^2 := by nlinarith only [mul_pos (show 0<1+S.value j by linarith) (sub_pos.mpr h₁)]
    exact mul_pos (mul_pos hW hZ) (sq_pos_of_ne_zero (hF j))
  refine ⟨A,hA,?_⟩
  intro i
  change appendixGaussJacobiWeight hβ i*(1-(S.value i)^2)*(f i)^2=A
  rw [←hVal i,show A=I (R*B j) from (hVal j).symm]
  by_cases hn : n=0
  · subst n
    have h : i=j := Subsingleton.elim (α := Fin 1) i j
    rw [h]
  have ht : (B i-B j).natDegree<n := by
    have hBound : (B i-B j).natDegree≤n := (natDegree_sub_le ..).trans (max_le (hB i) (hB j))
    by_contra! h
    have hEq : (B i-B j).natDegree=n := le_antisymm hBound h
    by_cases hz : B i-B j=0
    · rw [hz,natDegree_zero] at hEq
      exact hn hEq.symm
    have hc : (B i-B j).coeff (B i-B j).natDegree=(B i-B j).leadingCoeff := coeff_natDegree
    simp only [hEq,coeff_sub,hC,sub_self] at hc
    exact (leadingCoeff_ne_zero.mpr hz) hc.symm
  have h := jacobi_lowering_orthogonal (by norm_num : (-1:ℝ)< -1/2) hβ (B i-B j) ht
  change I (R*(B i-B j))=0 at h
  rw [mul_sub,map_sub,sub_eq_zero] at h
  exact h

end
end PersymmetricExtremals
