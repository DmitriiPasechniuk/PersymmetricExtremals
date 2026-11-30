import PersymmetricExtremals.Jacobi.Nodes
import PersymmetricExtremals.Jacobi.ZeroTransfer

/-! The ordered Jacobi roots define the squared
spectral zeros and scaled resolvent values. Positivity, ordering and
complete agreement with the scaled hypergeometric zero set
are proved before taking any spectral limit.
Source: the full Jacobi zero theorem and the edge scaling.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false

/-- The finite squared-edge spectral zeros in increasing order.
-/
def finiteSigma (a b : ℝ) (ha : -1<a) (hb : -1<b) (n : ℕ) (i : Fin n) : ℝ :=
  4*(n:ℝ)^2*shiftedRoots a b ha hb n i

/-- The scaled finite Jacobi resolvent eigenvalues in decreasing order.
-/
def finiteLambda (a b : ℝ) (ha : -1<a) (hb : -1<b) (n : ℕ) (i : Fin n) : ℝ :=
  2/finiteSigma a b ha hb n i

/-- Every finite squared spectral zero is positive, and the finite list strictly increases.
-/
theorem finiteSigma_properties {a b : ℝ} (ha : -1<a) (hb : -1<b) {n : ℕ} (hn : 0<n) :
    (∀ i:Fin n,0<finiteSigma a b ha hb n i) ∧ StrictMono (finiteSigma a b ha hb n) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hscale : 0<4*(n:ℝ)^2 := by positivity
  exact ⟨fun i => mul_pos hscale (shiftedRoots_properties ha hb i).2.1,
    fun i j hij => mul_lt_mul_of_pos_left ((shiftedRoots a b ha hb n).strictMono hij) hscale⟩

/-- The node formula for the finite squared spectral zero.
-/
theorem finiteSigma_node {a b : ℝ} (ha : -1<a) (hb : -1<b) {n : ℕ} (i : Fin n) :
    finiteSigma a b ha hb n i=2*(n:ℝ)^2*(1-(nodes a b ha hb n).value i) := by
  dsimp [finiteSigma,nodes]
  ring

/-- The real scaled Jacobi function is the shifted polynomial in its spectral coordinate.
-/
theorem scaledReal_eq_shifted (a b x : ℝ) (n : ℕ) :
    scaledReal a b n x=(shiftedPolynomial a b n).eval (x/(4*(n:ℝ)^2)) := by
  rw [shiftedPolynomial_eval]
  unfold scaledReal
  congr 1
  ring

/-- The scaled Jacobi function vanishes exactly at the canonical finite squared spectral zeros.
-/
theorem finiteSigma_zero_iff {a b : ℝ} (ha : -1<a) (hb : -1<b) {n : ℕ} (hn : 0<n) (x : ℝ) :
    normalized (a:ℂ) (b:ℂ) n (1-(x:ℂ)/(2*(n:ℂ)^2))=0 ↔
      ∃ i:Fin n,finiteSigma a b ha hb n i=x := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have he : 1-(x:ℂ)/(2*(n:ℂ)^2)=((1-x/(2*(n:ℝ)^2):ℝ):ℂ) := by push_cast; rfl
  rw [he,← realNormalized_zero_iff]
  change scaledReal a b n x=0 ↔ _
  rw [scaledReal_eq_shifted,shiftedRoots_exhaustive ha hb n]
  apply exists_congr
  intro i
  unfold finiteSigma
  rw [eq_div_iff (show 4*(n:ℝ)^2≠0 by positivity),mul_comm (shiftedRoots a b ha hb n i)]

end
end PersymmetricExtremals.Jacobi
