import PersymmetricExtremals.Jacobi.FiniteTrace

/-! The finite gap sum of the shifted Jacobi zeros. At a simple zero `t` of `p`, with
`p = (X - t) r`, one has `p'(t) = r(t)` and `p''(t) = 2 r'(t)`, so the logarithmic derivative of
`r` gives `∑_{k ≠ m} 1/(t - t_k) = p''(t)/(2p'(t))`. The hypergeometric equation
`t(1-t)p'' + (a+1-(a+b+2)t)p' + n(n+a+b+1)p = 0` evaluates the right side.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Polynomial Set
open scoped BigOperators

/-- The gap sum at a shifted Jacobi zero `t_m`:
`∑_{k ≠ m} t_m/(t_k - t_m) = (a+1-(a+b+2)t_m)/(2(1-t_m))`. -/
theorem shifted_gap_sum {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {n : ℕ} (m : Fin n) :
    (∑ k ∈ Finset.univ.erase m,
      shiftedRoots a b ha hb n m / (shiftedRoots a b ha hb n k - shiftedRoots a b ha hb n m)) =
      (a + 1 - (a + b + 2) * shiftedRoots a b ha hb n m) /
        (2 * (1 - shiftedRoots a b ha hb n m)) := by
  classical
  set p := shiftedPolynomial a b n with hpdef
  set t := shiftedRoots a b ha hb n m with htdef
  obtain ⟨_, hnodup, _, hsplit⟩ := shiftedPolynomial_roots ha hb n
  have hp0 : p ≠ 0 := shiftedPolynomial_ne_zero ha hb n
  have hmem : t ∈ p.roots := (shiftedRoots_properties ha hb m).1
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := (shiftedRoots_properties ha hb m).2
  have hroot : p.IsRoot t := (mem_roots hp0).mp hmem
  set r := p /ₘ (X - C t) with hrdef
  have hfac : (X - C t) * r = p := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfac
    exact hp0 hfac.symm
  have hroots : p.roots = t ::ₘ r.roots := by
    rw [← hfac, roots_mul (by rw [hfac]; exact hp0), roots_X_sub_C, Multiset.singleton_add]
  have hnot : t ∉ r.roots := by
    have h := hnodup
    rw [hroots, Multiset.nodup_cons] at h
    exact h.1
  have hrt : r.eval t ≠ 0 := by
    intro h
    exact hnot ((mem_roots hr0).mpr h)
  have hrsplit : r.Splits := hsplit.of_dvd hp0 ⟨X - C t, by rw [mul_comm]; exact hfac.symm⟩
  have hd1 : p.derivative.eval t = r.eval t := by
    rw [← hfac]
    simp [derivative_mul]
  have hd2 : p.derivative.derivative.eval t = 2 * r.derivative.eval t := by
    rw [← hfac]
    simp [derivative_mul]
    ring
  have hlog := hrsplit.eval_derivative_div_eval_of_ne_zero hrt
  have hsum : (r.roots.map fun z => 1 / (t - z)).sum =
      ∑ k ∈ Finset.univ.erase m, 1 / (t - shiftedRoots a b ha hb n k) := by
    have hall := shiftedRoots_sum ha hb n (fun z => 1 / (t - z))
    rw [hroots, Multiset.map_cons, Multiset.sum_cons, ← Finset.add_sum_erase _ _
      (Finset.mem_univ m)] at hall
    simp only [← htdef, sub_self, div_zero, zero_add] at hall
    exact hall
  have hode := congrArg (fun q : Polynomial ℝ => q.eval t) (shiftedPolynomial_equation (b := b) ha n)
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_zero] at hode
  rw [← hpdef, hroot.eq_zero, hd1, hd2] at hode
  have hone : 1 - t ≠ 0 := by linarith [ht01.2]
  have hterm : ∀ k ∈ Finset.univ.erase m,
      t / (shiftedRoots a b ha hb n k - t) = -t * (1 / (t - shiftedRoots a b ha hb n k)) := by
    intro k _
    rw [show t - shiftedRoots a b ha hb n k = -(shiftedRoots a b ha hb n k - t) by ring,
      one_div_neg_eq_neg_one_div]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hsum, ← hlog]
  field_simp
  linear_combination -1 * hode

end
end PersymmetricExtremals.Jacobi
