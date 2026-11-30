import PersymmetricExtremals.Bessel.Rayleigh

/-! Coordinatewise convergence and the exact first Rayleigh sum imply convergence
of the entire zero-padded Jacobi resolvent spectrum in L1. The argument uses
the discrete Scheffe identity and summable positive spectral tails.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Filter
open scoped Topology

/-- Discrete Scheffe convergence for nonnegative summable sequences.
-/
theorem nonnegative_scheffe {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ n, Summable (f n)) (hg : Summable g)
    (hfn : ∀ n k, 0 ≤ f n k) (hgn : ∀ k, 0 ≤ g k)
    (hp : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (g k)))
    (hm : Tendsto (fun n => ∑' k, f n k) atTop (𝓝 (∑' k, g k))) :
    Tendsto (fun n => ∑' k, |f n k-g k|) atTop (𝓝 0) := by
  have hb : ∀ n k, max (g k-f n k) 0 ≤ g k :=
    fun n k => max_le (sub_le_self _ (hfn n k)) (hgn k)
  have hd : ∀ n, Summable (fun k => max (g k-f n k) 0) :=
    fun n => hg.of_nonneg_of_le (fun k => le_max_right _ _) (hb n)
  have ht := tendsto_tsum_of_dominated_convergence hg
    (fun k => by simpa using ((tendsto_const_nhds (x := g k)).sub (hp k)).max (tendsto_const_nhds (x := (0:ℝ))))
    (Filter.Eventually.of_forall (fun n k => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact hb n k))
  simp only [tsum_zero] at ht
  have he : ∀ n, (∑' k, |f n k-g k|)=(∑' k,f n k)-(∑' k,g k)+2*(∑' k,max (g k-f n k) 0) := by
    intro n
    rw [← (hf n).tsum_sub hg,← tsum_mul_left,← ((hf n).sub hg).tsum_add ((hd n).mul_left 2)]
    apply tsum_congr
    intro k
    by_cases hk : f n k ≤ g k
    · rw [abs_of_nonpos (sub_nonpos.mpr hk),max_eq_left (sub_nonneg.mpr hk)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hk)),max_eq_right (sub_nonpos.mpr (le_of_not_ge hk))]
      ring
  simp_rw [he]
  simpa using (hm.sub (tendsto_const_nhds (x := ∑' k,g k))).add (ht.const_mul 2)

/-- The entire zero-padded Jacobi spectrum converges in L1 to the Bessel edge spectrum.
-/
theorem finiteLambdaAt_l1_tendsto {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    Tendsto (fun n : ℕ => ∑' k, |finiteLambdaAt a b ha hb n k- PersymmetricExtremals.Bessel.edgeValue a ha k|)
      atTop (𝓝 0) := by
  apply nonnegative_scheffe (finiteLambdaAt_summable ha hb) (PersymmetricExtremals.Bessel.edgeValue_summable ha)
    (finiteLambdaAt_nonneg ha hb) (fun k => ((PersymmetricExtremals.Bessel.edgeValue_properties ha).1 k).le)
    (finiteLambdaAt_tendsto ha hb)
  have he : (fun n : ℕ => ∑' k,finiteLambdaAt a b ha hb n k)=
      fun n : ℕ => ∑ i : Fin n,finiteLambda a b ha hb n i := by
    funext n
    exact finiteLambdaAt_tsum ha hb n id rfl
  rw [he,PersymmetricExtremals.Bessel.first_rayleigh_sum ha]
  exact finiteLambda_sum_tendsto ha hb

end
end PersymmetricExtremals.Jacobi
