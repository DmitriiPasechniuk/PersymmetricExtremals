import PersymmetricExtremals.Jacobi.FiniteTrace
import PersymmetricExtremals.Jacobi.FiniteSpectrum

/-! The normalized finite Jacobi function is the product over
its complete finite spectral zeros, at every complex argument.
This is the finite identity used to pass to the Bessel product.
Source: the real splitting, endpoint normalization and polynomial mapping to the complex field.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Polynomial Complex Set
set_option backward.isDefEq.respectTransparency false

/-- Products over the full Jacobi root multiset equal products over the canonical finite ordering.
-/
theorem shiftedRoots_prod {M : Type*} [CommMonoid M] {a b : ℝ}
    (ha : -1<a) (hb : -1<b) (n : ℕ) (f : ℝ → M) :
    ((shiftedPolynomial a b n).roots.map f).prod=∏ i:Fin n,f (shiftedRoots a b ha hb n i) := by
  have h := congrArg (fun s : Multiset ℝ => (s.map f).prod) (shiftedRoots_multiset ha hb n)
  simpa only [Multiset.map_map,Function.comp_def,Finset.prod] using h.symm

/-- The shifted real Jacobi polynomial is the product of its factors normalized to one at zero.
-/
theorem shiftedPolynomial_product {a b : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) (t : ℝ) :
    (shiftedPolynomial a b n).eval t=∏ i:Fin n,(1-t/shiftedRoots a b ha hb n i) := by
  let p := shiftedPolynomial a b n
  have hsplit := (shiftedPolynomial_roots ha hb n).2.2.2
  have ht := hsplit.eval_eq_prod_roots t
  have h0 := hsplit.eval_eq_prod_roots 0
  rw [shiftedPolynomial_zero,shiftedRoots_prod ha hb n] at h0
  rw [shiftedRoots_prod ha hb n] at ht
  have he : (∏ i:Fin n,(t-shiftedRoots a b ha hb n i))=
      (∏ i:Fin n,(0-shiftedRoots a b ha hb n i))*(∏ i:Fin n,(1-t/shiftedRoots a b ha hb n i)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    field_simp [(shiftedRoots_properties ha hb i).2.1.ne']
    ring
  rw [ht,he,← mul_assoc,← h0,one_mul]

end
end PersymmetricExtremals.Jacobi
