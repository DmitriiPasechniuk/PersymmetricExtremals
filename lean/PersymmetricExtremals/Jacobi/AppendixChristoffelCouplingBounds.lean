import PersymmetricExtremals.Jacobi.AppendixChristoffelModelBaseline
import PersymmetricExtremals.Jacobi.AppendixOrthogonalizationData
import PersymmetricExtremals.Operators.Spectral.OperatorNorm

namespace PersymmetricExtremals

open Polynomial Real Matrix Chains Operators PersymmetricExtremals.Finite.CosineModel
open scoped Matrix.Norms.L2Operator
noncomputable section

private theorem entry_le_opNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    |A i j|≤opNorm A := by
  let v : EuclideanSpace ℝ (Fin N) := PiLp.single 2 j 1
  let w := (EuclideanSpace.equiv (Fin N) ℝ).symm (A *ᵥ v)
  have hv : ‖v‖=1 := by
    dsimp only [v]
    rw [PiLp.norm_single,norm_one]
  let u : Fin N → ℝ := Pi.single j 1
  have hf : (fun k => v k)=u := by
    funext k
    change v.ofLp k=u k
    simp only [v,u,PiLp.single_apply,Pi.single_apply]
  have hw : w i=A i j := by
    dsimp only [w]
    change (A *ᵥ (fun k => v k)) i=A i j
    rw [hf,show u=Pi.single j (1:ℝ) from rfl,Matrix.mulVec_single_one]
    rfl
  have hNorm : ‖w‖≤opNorm A := by
    have H := Matrix.l2_opNorm_mulVec A v
    rw [hv,mul_one] at H
    exact H
  have hI := PiLp.norm_apply_le w i
  rw [hw,Real.norm_eq_abs] at hI
  exact hI.trans hNorm

/-- An adjacent positive Jacobi coupling is bounded by the Euclidean operator norm. -/
theorem appendix_recurrence_link_le_norm {n m : ℕ} (J : Jacobi (n+1)) (hm : 0<m) (hN : m≤n) :
    Finite.recurrenceLink J m≤opNorm J.matrix := by
  let i : Fin (n+1) := ⟨m-1,by omega⟩
  let j : Fin (n+1) := ⟨m,by omega⟩
  have hNe : i≠j := by intro h; have H := congrArg (fun k : Fin (n+1) => k.val) h; dsimp only [i,j] at H; omega
  have hJ : i.val+1=j.val := by dsimp only [i,j]; omega
  have hM : J.matrix i j=Finite.recurrenceLink J m := by
    change J.data.matrix 0 (n+1) i j=_
    rw [J.data.matrix_apply,ite_eq_right hNe,ite_eq_left hJ,zero_add]
    unfold Finite.recurrenceLink
    rw [ite_eq_right hm.ne']
  have h := entry_le_opNorm J.matrix i j
  rw [hM,abs_of_nonneg] at h
  · exact h
  · unfold Finite.recurrenceLink
    rw [ite_eq_right hm.ne']
    exact sqrt_nonneg _

/-- A finite measure's reconstructed Jacobi operator is bounded by a uniform bound on its support. -/
theorem appendix_reconstructed_norm_le {n : ℕ} (M : Finite.DiscreteMeasure (n+1))
    {C : ℝ} (hC : 0≤C) (hNode : ∀ i, |M.node i|≤C) :
    opNorm M.reconstructed.matrix≤C := by
  let A := M.reconstructed.matrix
  let hA := M.reconstructed.matrix_isHermitian
  have H := opNorm_aeval_eq (X : ℝ[X]) A hA
  simp only [aeval_X,eval_X] at H
  change opNorm A≤C
  rw [H]
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro j
  have hSpec := hA.eigenvalues_mem_spectrum_real j
  change hA.eigenvalues j∈spectrum ℝ M.reconstructed.matrix at hSpec
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,M.reconstructed_charpoly,Polynomial.IsRoot,eval_prod] at hSpec
  simp only [eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,
    sub_eq_zero] at hSpec
  obtain ⟨i,hi⟩ := hSpec
  rw [hi,Real.norm_eq_abs]
  exact hNode i

/-- The printed coupling estimates for the comparison measures. -/
theorem appendix_christoffel_couplings {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n m : ℕ, 0<m → m≤n →
      let J₀ := (shiftedModelMeasure hβ n).reconstructed
      let J := (appendixTargetMeasure hβ n).reconstructed
      Finite.recurrenceLink J m≤1 ∧
      Finite.recurrenceLink J₀ m≤opNorm J₀.matrix ∧ opNorm J₀.matrix≤C := by
  let D := |(1/4:ℝ)-β^2|
  let C := 1+2*D
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro n m hm hmN
  let M₀ := shiftedModelMeasure hβ n
  let M := appendixTargetMeasure hβ n
  have hZ (i : Fin (n+1)) : |M.node i|≤1 := by
    obtain ⟨hl,hr⟩ := articleNodes_interval hβ i
    exact abs_le.mpr ⟨hl.le,hr.le⟩
  have h₀ (i : Fin (n+1)) : |M₀.node i|≤C := by
    let x := node n (1/2) (betaRight β) i
    let e := epsilon β n
    have hx : |x|≤1 := Real.abs_cos_le_one _
    have he : 0≤1-e := sub_nonneg.mpr (epsilon_lt_one hβ).le
    have hD : |e|≤D := by
      rw [show e=epsilon β n from rfl,appendix_epsilon_abs]
      have H := shiftedSize_lower hβ (Nat.succ_pos n)
      have hN : (1:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hs : 1≤4*(shiftedSize β (n+1))^2 := by
        have hh : (3/4:ℝ)≤shiftedSize β (n+1) := by nlinarith only [H,hN]
        have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/4) hh 2
        nlinarith only [hh']
      exact div_le_self (abs_nonneg _) hs
    change |(1-e)*x+e|≤C
    calc
      _ ≤ |(1-e)*x|+|e| := abs_add_le _ _
      _ = (1-e)*|x|+|e| := by rw [abs_mul,abs_of_nonneg he]
      _ ≤ (1-e)*1+|e| := add_le_add_left (mul_le_mul_of_nonneg_left hx he) _
      _ ≤ _ := by dsimp only [C]; nlinarith only [hD,neg_le_abs e]
  exact ⟨(appendix_recurrence_link_le_norm M.reconstructed hm hmN).trans
    (appendix_reconstructed_norm_le M zero_le_one hZ),
    appendix_recurrence_link_le_norm M₀.reconstructed hm hmN,
    appendix_reconstructed_norm_le M₀ hC.le h₀⟩

end
end PersymmetricExtremals
