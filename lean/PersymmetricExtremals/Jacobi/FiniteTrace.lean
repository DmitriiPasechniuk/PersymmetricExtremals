import PersymmetricExtremals.Jacobi.Nodes
import PersymmetricExtremals.Jacobi.EndpointDerivatives

/-! The complete finite Jacobi zero list gives the polynomial
logarithmic derivative. Differentiating it evaluates both finite inverse
root sums from the endpoint derivatives.
Source: Polynomial.Splits.eval_derivative_div_eval_of_ne_zero and finite-sum differentiation.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Polynomial Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The sorted zero enumeration reproduces the full root multiset, with multiplicities.
-/
theorem shiftedRoots_multiset {a b : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) :
    ((Finset.univ:Finset (Fin n)).val.map (shiftedRoots a b ha hb n))=
      (shiftedPolynomial a b n).roots := by
  classical
  have h := congrArg Finset.val (Finset.map_orderEmbOfFin_univ
    (shiftedPolynomial a b n).roots.toFinset
    ((Multiset.toFinset_card_of_nodup (shiftedPolynomial_roots ha hb n).2.1).trans
      (shiftedPolynomial_roots ha hb n).1))
  simpa only [Finset.map_val,RelEmbedding.coe_toEmbedding,Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (shiftedPolynomial_roots ha hb n).2.1,shiftedRoots] using h

/-- A sum over the complete root multiset equals the canonical finite Jacobi index sum.
-/
theorem shiftedRoots_sum {a b : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) (f : ℝ → ℝ) :
    ((shiftedPolynomial a b n).roots.map f).sum=∑ i:Fin n,f (shiftedRoots a b ha hb n i) := by
  have h := congrArg (fun s : Multiset ℝ => (s.map f).sum) (shiftedRoots_multiset ha hb n)
  simpa only [Multiset.map_map,Function.comp_def,Finset.sum] using h.symm

/-- The Jacobi logarithmic derivative is the sum over its complete canonically ordered finite zeros.
-/
theorem shifted_logarithmic_derivative {a b : ℝ} (ha : -1<a) (hb : -1<b)
    (n : ℕ) {x : ℝ} (hx : (shiftedPolynomial a b n).eval x≠0) :
    (shiftedPolynomial a b n).derivative.eval x/(shiftedPolynomial a b n).eval x=
      ∑ i:Fin n,1/(x-shiftedRoots a b ha hb n i) := by
  rw [(shiftedPolynomial_roots ha hb n).2.2.2.eval_derivative_div_eval_of_ne_zero hx,
    shiftedRoots_sum ha hb]

/-- The finite shifted Jacobi inverse-root sum has its exact closed formula.
-/
theorem shifted_inverse_root_sum {a b : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) :
    (∑ i:Fin n,1/shiftedRoots a b ha hb n i)=(n:ℝ)*(n+a+b+1)/(a+1) := by
  have h := shifted_logarithmic_derivative ha hb n (x := 0) (by rw [shiftedPolynomial_zero]; norm_num)
  rw [shiftedPolynomial_zero,shiftedPolynomial_derivative_zero ha] at h
  simp only [div_one,zero_sub,one_div_neg_eq_neg_one_div,Finset.sum_neg_distrib] at h
  simpa only [neg_mul,neg_div,neg_inj] using h.symm

end
end PersymmetricExtremals.Jacobi
