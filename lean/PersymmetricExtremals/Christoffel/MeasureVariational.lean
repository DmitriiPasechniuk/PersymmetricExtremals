import PersymmetricExtremals.Christoffel.MeasurePolynomial

namespace PersymmetricExtremals.Christoffel.PolynomialFamily

open Polynomial Set MeasureTheory
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ} (hμ : ∀ᵐ x ∂μ, x∈Icc L 1)
variable {N : ℕ} (P : PolynomialFamily μ N)

/-- The kernel polynomial uses the first (m) orthonormal degrees. -/
def kernelPolynomial (m : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.univ.filter (fun j : Fin N => j.val<m), (P.polynomial i).eval y • P.polynomial i

def kernel (m : ℕ) (x y : ℝ) : ℝ := (P.kernelPolynomial m y).eval x

def value (m : ℕ) (y : ℝ) : ℝ := (P.kernel m y y)⁻¹

def minimizer (m : ℕ) (y : ℝ) : ℝ[X] := P.value m y • P.kernelPolynomial m y

/-- The link of two successive positive-leading orthonormal polynomials. -/
def coupling (j : ℕ) : ℝ :=
  if h : 0<j ∧ j<N then
    (P.polynomial ⟨j-1,(Nat.sub_le ..).trans_lt h.2⟩).leadingCoeff/
      (P.polynomial ⟨j,h.2⟩).leadingCoeff else 0

omit [IsProbabilityMeasure μ] in
theorem coupling_eq {j : ℕ} (h₀ : 0<j) (hj : j<N) :
    P.coupling j=
      (P.polynomial ⟨j-1,(Nat.sub_le ..).trans_lt hj⟩).leadingCoeff/(P.polynomial ⟨j,hj⟩).leadingCoeff :=
  dite_eq_left ⟨h₀,hj⟩

omit [IsProbabilityMeasure μ] in
theorem coupling_pos {j : ℕ} (h₀ : 0<j) (hj : j<N) : 0<P.coupling j := by
  rw [P.coupling_eq h₀ hj]
  exact div_pos (P.leading_pos _) (P.leading_pos _)

omit [IsProbabilityMeasure μ] in
theorem kernel_sum (m : ℕ) (x y : ℝ) :
    P.kernel m x y=∑ i ∈ Finset.univ.filter (fun j : Fin N => j.val<m),
      (P.polynomial i).eval x*(P.polynomial i).eval y := by
  unfold kernel kernelPolynomial
  simp only [eval_finsetSum,eval_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [IsProbabilityMeasure μ] in
theorem kernelPolynomial_degree {m : ℕ} (hm : 0<m) (y : ℝ) :
    (P.kernelPolynomial m y).natDegree<m := by
  apply Nat.lt_of_le_pred hm
  unfold kernelPolynomial
  refine (natDegree_sum_le ..).trans (Finset.sup_le fun j hj => ?_)
  exact (natDegree_smul_le ..).trans (by
    rw [P.degree]
    exact Nat.le_sub_one_of_lt (Finset.mem_filter.mp hj).2)

theorem kernel_pos {m : ℕ} (h₀ : 0<m) (hm : m≤N) (y : ℝ) : 0<P.kernel m y y := by
  rw [P.kernel_sum]
  let j : Fin N := ⟨0,h₀.trans_le hm⟩
  have hj : j∈Finset.univ.filter (fun k : Fin N => k.val<m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j,h₀⟩
  have H := Finset.single_le_sum (f := fun i => (P.polynomial i).eval y*(P.polynomial i).eval y)
    (fun i _ => mul_self_nonneg _) hj
  rw [P.polynomial_zero_eq_one j rfl,eval_one,one_mul] at H
  exact zero_lt_one.trans_le H

theorem reproducing {m : ℕ} (hm : m≤N) (y : ℝ) (q : ℝ[X]) (hq : q.natDegree<m) :
    pairing hμ (P.kernelPolynomial m y) q=q.eval y := by
  have hExp := congrArg (fun q : ℝ[X] => q.eval y) (P.expansion hμ q (hq.trans_le hm))
  simp only [eval_finsetSum,eval_smul,smul_eq_mul] at hExp
  rw [pairing_comm]
  change pairingLinear hμ q (P.kernelPolynomial m y)=_
  unfold kernelPolynomial
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  change (∑ i ∈ Finset.univ.filter (fun j : Fin N => j.val<m),
    (P.polynomial i).eval y*pairing hμ q (P.polynomial i))=_
  simp_rw [pairing_comm hμ q]
  rw [hExp,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val<m
  · rw [ite_eq_left hi,mul_comm]
  · rw [ite_eq_right hi,P.orthogonal_lower hμ i q (hq.trans_le (le_of_not_gt hi)),zero_mul]

omit [IsProbabilityMeasure μ] in
theorem minimizer_degree {m : ℕ} (h₀ : 0<m) (y : ℝ) :
    (P.minimizer m y).natDegree<m :=
  (natDegree_smul_le ..).trans_lt (P.kernelPolynomial_degree h₀ y)

theorem minimizer_value {m : ℕ} (h₀ : 0<m) (hm : m≤N) (y : ℝ) :
    (P.minimizer m y).eval y=1 := by
  change ((P.kernel m y y)⁻¹ • P.kernelPolynomial m y).eval y=1
  rw [eval_smul,smul_eq_mul]
  exact inv_mul_cancel₀ (P.kernel_pos h₀ hm y).ne'

theorem minimizer_norm {m : ℕ} (h₀ : 0<m) (hm : m≤N) (y : ℝ) :
    pairing hμ (P.minimizer m y) (P.minimizer m y)=P.value m y := by
  let K := P.kernelPolynomial m y
  let Λ := P.value m y
  have H : pairing hμ K K=P.kernel m y y := P.reproducing hμ hm y K (P.kernelPolynomial_degree h₀ y)
  change pairing hμ (Λ • K) (Λ • K)=Λ
  rw [pairing_mul_C_left,pairing_mul_C_right,H]
  change Λ*((P.kernel m y y)⁻¹*P.kernel m y y)=Λ
  rw [inv_mul_cancel₀ (P.kernel_pos h₀ hm y).ne',mul_one]

/-- The printed least value is attained in the compact probability measure. -/
theorem minimum {m : ℕ} (h₀ : 0<m) (hm : m≤N) (y : ℝ) :
    IsLeast {s : ℝ | ∃ q : ℝ[X], q.natDegree<m ∧ q.eval y=1 ∧ s=pairing hμ q q} (P.value m y) ∧
      (P.minimizer m y).natDegree<m ∧ (P.minimizer m y).eval y=1 ∧
      pairing hμ (P.minimizer m y) (P.minimizer m y)=P.value m y := by
  let R := P.minimizer m y
  have hR := P.minimizer_degree h₀ y
  have hY := P.minimizer_value h₀ hm y
  have hS := P.minimizer_norm hμ h₀ hm y
  refine ⟨⟨⟨R,hR,hY,hS.symm⟩,?_⟩,hR,hY,hS⟩
  rintro s ⟨q,hq,hy,rfl⟩
  let d := q-R
  have hd : d.natDegree<m := (natDegree_sub_le ..).trans_lt (max_lt hq hR)
  have he : d.eval y=0 := by dsimp only [d,R]; rw [eval_sub,hy,hY,sub_self]
  have hO : pairing hμ R d=0 := by
    change pairing hμ (P.value m y • P.kernelPolynomial m y) d=0
    rw [pairing_mul_C_left,P.reproducing hμ hm y d hd,he,mul_zero]
  have hEq : q=R+d := by dsimp only [d]; abel
  conv_rhs => rw [hEq]
  rw [pairing_mul_self_add hμ hO]
  exact hS ▸ le_add_of_nonneg_right (pairing_self_nonneg hμ d)

include hμ in
/-- Along the degree cap, the least value decreases. -/
theorem value_antitone {m m' : ℕ} (h₀ : 0<m) (hm : m≤m') (hmN : m'≤N) (y : ℝ) :
    P.value m' y≤P.value m y := by
  obtain ⟨_,hD,hY,hS⟩ := P.minimum hμ h₀ (hm.trans hmN) y
  exact (P.minimum hμ (h₀.trans_le hm) hmN y).1.2
    ⟨P.minimizer m y,hD.trans_le hm,hY,hS.symm⟩

theorem coupling_product {m : ℕ} (hm : m<N) :
    (∏ j ∈ Finset.range m, P.coupling (j+1))=(P.polynomial ⟨m,hm⟩).leadingCoeff⁻¹ := by
  induction m with
  | zero => rw [Finset.prod_range_zero,P.polynomial_zero_eq_one ⟨0,hm⟩ rfl,leadingCoeff_one,inv_one]
  | succ m ih =>
    rw [Finset.prod_range_succ,ih (Nat.lt_of_succ_lt hm),P.coupling_eq (Nat.succ_pos m) hm]
    have he : P.polynomial ⟨m+1-1,(Nat.sub_le ..).trans_lt hm⟩=
        P.polynomial ⟨m,Nat.lt_of_succ_lt hm⟩ := rfl
    rw [he,div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ (P.leading_pos _).ne',one_mul]

/-- The monic minimum has the printed squared coupling product. -/
theorem monic_minimum {m : ℕ} (hm : m<N) :
    let A := (∏ j ∈ Finset.range m, P.coupling (j+1))^2
    let R := ((P.polynomial ⟨m,hm⟩).leadingCoeff)⁻¹ • P.polynomial ⟨m,hm⟩
    IsLeast {s : ℝ | ∃ q : ℝ[X], IsMonicOfDegree q m ∧ s=pairing hμ q q} A ∧
      IsMonicOfDegree R m ∧ pairing hμ R R=A := by
  let i : Fin N := ⟨m,hm⟩
  let q := P.polynomial i
  let a := q.leadingCoeff
  let R := a⁻¹ • q
  have ha : 0<a := P.leading_pos i
  have hR : IsMonicOfDegree R m := by
    constructor
    · change (a⁻¹ • q).natDegree=m
      rw [smul_eq_C_mul,natDegree_C_mul (inv_ne_zero ha.ne')]
      exact P.degree i
    · apply Monic.def.mpr
      change (a⁻¹ • q).leadingCoeff=1
      rw [smul_eq_C_mul,leadingCoeff_mul,leadingCoeff_C,show q.leadingCoeff=a from rfl,inv_mul_cancel₀ ha.ne']
  change IsLeast _ ((∏ j ∈ Finset.range m, P.coupling (j+1))^2) ∧ _ ∧ _
  have hProd : (∏ j ∈ Finset.range m, P.coupling (j+1))=a⁻¹ := P.coupling_product hm
  rw [hProd]
  have hMass : pairing hμ R R=(a⁻¹)^2 := by
    change pairing hμ (a⁻¹ • P.polynomial i) (a⁻¹ • P.polynomial i)=(a⁻¹)^2
    rw [pairing_mul_C_left,pairing_mul_C_right,P.pairing_eq_ite hμ,ite_eq_left rfl,mul_one,pow_two]
  refine ⟨⟨⟨R,hR,hMass.symm⟩,?_⟩,hR,hMass⟩
  rintro s ⟨f,hf,rfl⟩
  by_cases h₀ : m=0
  · have hf₀ : f=1 := isMonicOfDegree_zero_iff.mp (h₀ ▸ hf)
    have hR₀ : R=1 := isMonicOfDegree_zero_iff.mp (h₀ ▸ hR)
    rw [hf₀,←hR₀,hMass]
  let d := f-R
  have hd : d.natDegree<m := hf.natDegree_sub_lt h₀ hR
  have hO : pairing hμ R d=0 := by
    change pairing hμ (a⁻¹ • P.polynomial i) d=0
    rw [pairing_mul_C_left,P.orthogonal_lower hμ i d hd,mul_zero]
  have hEq : f=R+d := by dsimp only [d]; abel
  conv_rhs => rw [hEq]
  rw [pairing_mul_self_add hμ hO]
  exact hMass ▸ le_add_of_nonneg_right (pairing_self_nonneg hμ d)

end
end PersymmetricExtremals.Christoffel.PolynomialFamily
