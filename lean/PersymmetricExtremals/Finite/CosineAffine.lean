import PersymmetricExtremals.Finite.CosineGround
import PersymmetricExtremals.Finite.Article
import PersymmetricExtremals.Jacobi.EdgeZeroBound

namespace PersymmetricExtremals.Finite.CosineModel

noncomputable section
open Chains Operators Matrix Polynomial
open scoped BigOperators
variable {n : ℕ} {γ d β : ℝ}

/-- Affine change of finite Jacobi coefficients, with canonical zero tails. -/
def affine {N : ℕ} (J : Jacobi N) (c e : ℝ) : Jacobi N where
  data := {
    b := fun m => if m < N then c * J.data.b m + e else 0
    aSq := fun m => c^2 * J.data.aSq m }
  coupling_nonneg m := mul_nonneg (sq_nonneg c) (J.coupling_nonneg m)
  coupling_zero := by change c^2*J.data.aSq 0=0; rw [J.coupling_zero,mul_zero]
  diagonal_tail m hm := by simp [not_lt.mpr hm]
  coupling_tail m hm := by change c^2*J.data.aSq m=0; rw [J.coupling_tail m hm,mul_zero]

theorem affine_matrix {N : ℕ} (J : Jacobi N) {c : ℝ} (hc : 0 ≤ c) (e : ℝ) :
    (affine J c e).matrix = c • J.matrix + Matrix.scalar (Fin N) e := by
  have hs (m : ℕ) : Real.sqrt (c^2*J.data.aSq m)=c*Real.sqrt (J.data.aSq m) := by
    rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]
  ext i j
  have hi := i.isLt
  simp only [Jacobi.matrix,JacobiData.matrix_apply,Nat.zero_add,affine,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.scalar_apply,Matrix.diagonal_apply]
  split_ifs <;> simp_all only [mul_zero,add_zero]

theorem affine_irreducible {N : ℕ} {J : Jacobi N} (hJ : J.Irreducible) {c : ℝ}
    (hc : c ≠ 0) (e : ℝ) : (affine J c e).Irreducible := by
  intro m hm hmn
  exact mul_pos (sq_pos_of_ne_zero hc) (hJ m hm hmn)

private theorem scalar_eq_smul_one {N : ℕ} (e : ℝ) :
    Matrix.scalar (Fin N) e = e • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j
  by_cases hij : i = j
  · simp [Matrix.scalar_apply, hij]
  · simp [Matrix.scalar_apply, hij]

theorem affine_spectrum {N : ℕ} (J : Jacobi N) {c : ℝ} (hc : 0 < c) (e x : ℝ) :
    c*x+e ∈ spectrum ℝ (affine J c e).matrix ↔ x ∈ spectrum ℝ J.matrix := by
  rw [affine_matrix J hc.le, add_comm]
  change c*x+e ∈ spectrum ℝ (algebraMap ℝ (Matrix (Fin N) (Fin N) ℝ) e + c • J.matrix) ↔ _
  rw [spectrum.add_mem_add_iff]
  exact spectrum.smul_mem_smul_iff (r := Units.mk0 c hc.ne')

/-- The affine comparison chain uses the printed `c_β/(4N²)`. -/
def epsilon (β : ℝ) (n : ℕ) : ℝ :=
  (1/4-β^2) / (4 * shiftedSize β (n+1)^2)

theorem epsilon_lt_one (hβ : -1 < β) : epsilon β n < 1 := by
  have hs : (3/4:ℝ) < shiftedSize β (n+1) := by
    unfold shiftedSize
    push_cast
    linarith [show (0:ℝ) ≤ n by positivity]
  unfold epsilon
  apply (div_lt_iff₀ (by positivity)).2
  nlinarith [sq_nonneg β, mul_pos (sub_pos.mpr hs) (show 0 < shiftedSize β (n+1)+(3/4:ℝ) by linarith)]

def shiftedModel (hβ : -1 < β) (n : ℕ) : Jacobi (n+1) :=
  affine (betaModel hβ n) (1-epsilon β n) (epsilon β n)

theorem cosineNode_lt_one (hγ : 0 < γ) (hd : 0 < d) (i : Fin (n+1)) :
    node n γ d i < 1 := by
  rw [← Real.cos_zero]
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
  have hh := step_pos (n := n) hγ hd
  apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
  · rw [← size_mul_step (n := n) hγ hd]
    exact mul_le_mul_of_nonneg_right (by unfold size; linarith) hh.le
  · exact mul_pos (by positivity) hh

/-- The shifted nodes `z_k⁰`, with `i` denoting printed `i+1`. -/
def shiftedNodes (hβ : -1 < β) (n : ℕ) : Nodes (n+1) where
  value i := (1-epsilon β n) * node n (1/2) (betaRight β) i + epsilon β n
  strictAnti := by
    intro i j hij
    have h := mul_lt_mul_of_pos_left
      (node_strictAnti (γ := 1/2) (by norm_num) (betaRight_pos hβ) hij)
      (sub_pos.mpr (epsilon_lt_one (n := n) hβ))
    linarith only [h]

theorem shiftedNode_lt_one (hβ : -1 < β) (i : Fin (n+1)) :
    (shiftedNodes hβ n).value i < 1 := by
  have hc := sub_pos.mpr (epsilon_lt_one (n := n) hβ)
  have hz := mul_lt_mul_of_pos_left (cosineNode_lt_one (γ := 1/2) (by norm_num) (betaRight_pos hβ) i) hc
  change (1-epsilon β n) * node n (1/2) (betaRight β) i + epsilon β n < 1
  linarith

theorem shiftedModel_matrix (hβ : -1 < β) :
    (shiftedModel hβ n).matrix =
      (1-epsilon β n) • (betaModel hβ n).matrix + (epsilon β n) • 1 := by
  unfold shiftedModel
  rw [affine_matrix _ (sub_nonneg.mpr (epsilon_lt_one hβ).le), scalar_eq_smul_one]

theorem shiftedModel_persymmetric (hβ : -1 < β) :
    (shiftedModel hβ n).matrix.submatrix Fin.rev Fin.rev = (shiftedModel hβ n).matrix := by
  rw [shiftedModel_matrix]
  have h := model_persymmetric (n := n) (γ := 1/2) (by norm_num) (betaRight_pos hβ)
  ext i j
  have he := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => A i j) h
  change (betaModel hβ n).matrix i.rev j.rev = (betaModel hβ n).matrix i j at he
  simp [Matrix.submatrix_apply, he, Matrix.one_apply, Fin.rev_injective.eq_iff]

theorem shiftedModel_spectrum (hβ : -1 < β) :
    spectrum ℝ (shiftedModel hβ n).matrix = Set.range (shiftedNodes hβ n).value := by
  let c := 1-epsilon β n
  let e := epsilon β n
  have hc : 0 < c := sub_pos.mpr (epsilon_lt_one hβ)
  ext z
  have h : c*((z-e)/c)+e = z := by field_simp [hc.ne']; ring
  nth_rw 1 [← h]
  rw [shiftedModel, affine_spectrum _ hc]
  change (z-e)/c ∈ spectrum ℝ (model n (1/2) (betaRight β) (by norm_num) (betaRight_pos hβ)).matrix
    ↔ z ∈ Set.range (shiftedNodes hβ n).value
  rw [model_spectrum]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change c * node n (1/2) (betaRight β) i + e = z
    rw [hi, h]
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change c * node n (1/2) (betaRight β) i + e = z at hi
    rw [← hi, add_sub_cancel_right, mul_div_cancel_left₀ _ hc.ne']

theorem shiftedModel_charpoly (hβ : -1 < β) :
    (shiftedModel hβ n).matrix.charpoly = (shiftedNodes hβ n).polynomial := by
  apply (shiftedNodes hβ n).eq_polynomial (Matrix.charpoly_monic _)
    (by simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
  intro i
  apply Matrix.mem_spectrum_iff_isRoot_charpoly.mp
  rw [shiftedModel_spectrum]
  exact ⟨i, rfl⟩

theorem shiftedModel_green (hβ : -1 < β) :
    (shiftedModel hβ n).green = (1-epsilon β n)⁻¹ • (betaModel hβ n).green := by
  let J := betaModel hβ n
  let c := 1-epsilon β n
  have hc : 0 < c := sub_pos.mpr (epsilon_lt_one hβ)
  have hs : (1:ℝ) ∉ spectrum ℝ J.matrix := by
    intro hz
    change 1 ∈ spectrum ℝ (model n (1/2) (betaRight β) (by norm_num) (betaRight_pos hβ)).matrix at hz
    rw [model_spectrum] at hz
    obtain ⟨i, hi⟩ := hz
    exact (cosineNode_lt_one (γ := 1/2) (by norm_num) (betaRight_pos hβ) i).ne hi
  have hu : IsUnit (1-J.matrix) := by simpa [spectrum.mem_iff] using hs
  have hdet := (Matrix.isUnit_iff_isUnit_det (1-J.matrix)).mp hu
  have hA : (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) - (shiftedModel hβ n).matrix =
      c • (1 - J.matrix) := by
    rw [shiftedModel_matrix]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c, J]
    ring
  simp only [Jacobi.green, hA]
  let : Invertible c := invertibleOfNonzero hc.ne'
  rw [Matrix.inv_smul _ _ hdet, invOf_eq_inv]

theorem shiftedModel_half (hβ : -1 < β) (h : β = -1/2 ∨ β = 1/2) :
    shiftedModel hβ n = (persymmetricJacobi β hβ n).val := by
  have hε : epsilon β n = 0 := by
    unfold epsilon
    rcases h with h | h <;> rw [h] <;> norm_num
  have hvalues : (shiftedNodes hβ n).value = (articleNodes β hβ (n+1)).value := by
    funext i
    change (1-epsilon β n) * node n (1/2) (betaRight β) i + epsilon β n =
      (articleNodes β hβ (n+1)).value i
    rw [hε, sub_zero, one_mul, add_zero, ← (edgeAngle_properties hβ i).2, edgeAngle_exact_half hβ h]
    unfold modelAngle node step
    rw [beta_size]
    congr 1
    ring
  have hchar := shiftedModel_charpoly (n := n) hβ
  rw [Nodes.polynomial, hvalues] at hchar
  let S := articleNodes β hβ (n+1)
  let J₀ : Fiber (n+1) S.polynomial :=
    ⟨shiftedModel hβ n,
      affine_irreducible (model_irreducible (by norm_num) (betaRight_pos hβ))
        (sub_pos.mpr (epsilon_lt_one hβ)).ne' _, hchar⟩
  have hJ₀ : J₀.val.matrix.submatrix Fin.rev Fin.rev = J₀.val.matrix := shiftedModel_persymmetric hβ
  have hunique : J₀ = persymmetricFiber S :=
    (exists_unique_persymmetric S).unique hJ₀ (persymmetricFiber_symmetric S)
  exact congrArg Subtype.val hunique

end
end PersymmetricExtremals.Finite.CosineModel
