import PersymmetricExtremals.Jacobi.FiniteSpectrum
import PersymmetricExtremals.Jacobi.LocalZeros
import PersymmetricExtremals.Bessel.Enumeration

/-! The complete finite spectral zeros are compared with the same
Bessel zero set through small-neighborhood existence and compact-gap
exclusion. These are the inputs for fixed-index convergence.
Source: the full finite zero theorem and compact-uniform Mehler--Heine stability.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The kth squared finite Jacobi zero, with zero padding before that index exists.
-/
def finiteSigmaAt (a b : ℝ) (ha : -1<a) (hb : -1<b) (n k : ℕ) : ℝ :=
  if hk : k<n then finiteSigma a b ha hb n ⟨k,hk⟩ else 0

/-- Below the number of zeros, the padded finite zero is the ordered finite spectral value.
-/
theorem finiteSigmaAt_eq {a b : ℝ} (ha : -1<a) (hb : -1<b) {n k : ℕ} (hk : k<n) :
    finiteSigmaAt a b ha hb n k=finiteSigma a b ha hb n ⟨k,hk⟩ := by
  rw [finiteSigmaAt,dite_eq_left hk]

/-- Every enumerated finite squared spectral zero is a zero of the same scaled Jacobi function used in Mehler--Heine.
-/
theorem finiteSigma_is_zero {a b : ℝ} (ha : -1<a) (hb : -1<b) {n : ℕ} (hn : 0<n) (i : Fin n) :
    normalized (a:ℂ) (b:ℂ) n (1-(finiteSigma a b ha hb n i:ℂ)/(2*(n:ℂ)^2))=0 :=
  (finiteSigma_zero_iff ha hb hn _).mpr ⟨i,rfl⟩

/-- Every Bessel spectral zero is eventually approximated by a canonical finite squared Jacobi zero.
-/
theorem finiteSigma_approximation {a b x ε : ℝ} (ha : -1<a) (hb : -1<b)
    (hx : PersymmetricExtremals.Bessel.normalized (a:ℂ) (x:ℂ)=0) (hε : 0<ε) :
    ∀ᶠ n:ℕ in atTop,∃ i:Fin n,|finiteSigma a b ha hb n i-x|<ε := by
  filter_upwards [scaled_zero_approximation (b := b) ha hx hε,eventually_gt_atTop (0:ℕ)] with n hn hnpos
  obtain ⟨z,hz,hzero⟩ := hn
  have he : ((1-z/(2*(n:ℝ)^2):ℝ):ℂ)=1-(z:ℂ)/(2*(n:ℂ)^2) := by push_cast; rfl
  rw [he] at hzero
  obtain ⟨i,hi⟩ := (finiteSigma_zero_iff ha hb hnpos z).mp hzero
  exact ⟨i,hi ▸ hz⟩

/-- A real compact interval containing no Bessel zero eventually contains no finite scaled Jacobi zero.
-/
theorem finite_zero_exclusion_interval {a b A B : ℝ} (ha : -1<a)
    (hgap : ∀ x∈Icc A B,PersymmetricExtremals.Bessel.normalized (a:ℂ) (x:ℂ)≠0) :
    ∀ᶠ n:ℕ in atTop,∀ x∈Icc A B,
      normalized (a:ℂ) (b:ℂ) n (1-(x:ℂ)/(2*(n:ℂ)^2))≠0 := by
  have h := scaled_nonvanishing_compact (b := (b:ℂ)) (by simpa using ha)
    (isCompact_Icc.image Complex.continuous_ofReal)
    (show ∀ z∈Complex.ofReal '' Icc A B,PersymmetricExtremals.Bessel.normalized (a:ℂ) z≠0 from by
      rintro z ⟨x,hx,rfl⟩
      exact hgap x hx)
  filter_upwards [h] with n hn x hx
  exact hn (x:ℂ) ⟨x,hx,rfl⟩

end
end PersymmetricExtremals.Jacobi
