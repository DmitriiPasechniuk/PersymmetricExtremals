import PersymmetricExtremals.Bessel.Wave

/-! The Bessel wave oscillates beyond every finite radius. Consequently
the entire function has unboundedly many positive real spectral
zeros.
Source: Sturm oscillation, proved here from the restoring equation and the mean value theorem.
-/
namespace PersymmetricExtremals.Bessel
noncomputable section
open Real Set
set_option backward.isDefEq.respectTransparency false

/-- Beyond an explicit finite radius the Bessel wave has a uniformly positive restoring coefficient.
-/
theorem wave_restoring_bound (a : ℝ) {x : ℝ} (hx : 2*(a^2+1)≤x) :
    1/2≤1+(1/4-a^2)/x^2 := by
  have hxpos : 0<x := by nlinarith [sq_nonneg a]
  have hdiv : (-1/2:ℝ)≤(1/4-a^2)/x^2 :=
    (le_div_iff₀ (sq_pos_of_pos hxpos)).mpr (by nlinarith [sq_nonneg (x-1)])
  linarith

/-- The positive-axis Bessel wave has a zero beyond every prescribed radius.
-/
theorem wave_zero_above {a : ℝ} (ha : -1<a) (B : ℝ) :
    ∃ x:ℝ,B<x ∧ 0<x ∧ normalized (a:ℂ) ((x^2:ℝ):ℂ)=0 := by
  let R := max (B+1) (2*(a^2+1))
  have hxpos : ∀ x∈Ici R,0<x := by
    intro x hx
    have hR : 2*(a^2+1)≤R := le_max_right _ _
    exact lt_of_lt_of_le (by nlinarith [sq_nonneg a]) (hR.trans hx)
  obtain ⟨x,hx,hzero⟩ := restoring_has_zero (R := R) (c := (1/2:ℝ)) (by norm_num)
    (fun x hx => wave_hasDerivAt a (hxpos x hx))
    (fun x hx => waveSlope_hasDerivAt a (hxpos x hx))
    (fun x hx => wave_equation ha (hxpos x hx))
    (fun x hx => wave_restoring_bound a ((le_max_right _ _).trans hx))
  refine ⟨x,?_,hxpos x hx,(wave_zero_iff a (hxpos x hx)).mp hzero⟩
  have hR : B+1≤R := le_max_left _ _
  linarith [hR.trans hx]

/-- The real spectral zero set of the normalized entire Bessel function.
-/
def spectralZeros (a : ℝ) : Set ℝ := {x | normalized (a:ℂ) (x:ℂ)=0}

/-- Every member of the spectral zero set is strictly positive.
-/
theorem spectralZero_pos {a : ℝ} (ha : -1<a) {x : ℝ} (hx : x∈spectralZeros a) : 0<x := by
  obtain ⟨r,hr,he⟩ := normalized_zero_positive ha hx
  exact (Complex.ofReal_injective he) ▸ hr

/-- The spectral zero set is unbounded above.
-/
theorem spectralZero_above {a : ℝ} (ha : -1<a) (B : ℝ) :
    ∃ x∈spectralZeros a,B<x := by
  obtain ⟨x,hx,hp,hzero⟩ := wave_zero_above ha (max B 1)
  refine ⟨x^2,hzero,?_⟩
  have hB := lt_of_le_of_lt (le_max_left B 1) hx
  have h1 := lt_of_le_of_lt (le_max_right B 1) hx
  nlinarith [sq_nonneg (x-1)]

end
end PersymmetricExtremals.Bessel
