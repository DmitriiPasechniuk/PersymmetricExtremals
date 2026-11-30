import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The coordinate-plane rotations used in the printed finite
algorithm preserve orthogonality and every diagonal entry off the two
selected coordinates. A pair straddling the desired mean can set one
of its entries to that mean by the intermediate value theorem.
-/
namespace PersymmetricExtremals.Finite
noncomputable section
open Real Matrix Set
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rotation acting on the two chosen coordinate axes. -/
def coordinateRotation (i j : ι) (θ : ℝ) : Matrix ι ι ℝ :=
  (1-single i i 1-single j j 1)+
    Real.cos θ • (single i i 1+single j j 1)+
    Real.sin θ • (single j i 1-single i j 1)

theorem coordinateRotation_transpose_mul (i j : ι) (hij : i≠j) (θ : ℝ) :
    (coordinateRotation i j θ)ᵀ*coordinateRotation i j θ=1 := by
  simp only [coordinateRotation,Matrix.transpose_add,Matrix.transpose_sub,
    Matrix.transpose_smul,Matrix.transpose_one,Matrix.transpose_single,
    add_mul,sub_mul,mul_add,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij,
    Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hij),
    one_mul]
  ext u v
  by_cases hui : u=i <;> by_cases huj : u=j <;>
    by_cases hvi : v=i <;> by_cases hvj : v=j <;>
    simp_all [Matrix.single,Matrix.one_apply,smul_eq_mul,eq_comm] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

theorem coordinateRotation_mul_transpose (i j : ι) (hij : i≠j) (θ : ℝ) :
    coordinateRotation i j θ*(coordinateRotation i j θ)ᵀ=1 :=
  mul_eq_one_comm.mp (coordinateRotation_transpose_mul i j hij θ)

/-- The conjugated diagonal is an explicit continuous scalar expression. -/
theorem coordinateRotation_diagonal (A : Matrix ι ι ℝ) (i j : ι) (hij : i≠j) (θ : ℝ) :
    ((coordinateRotation i j θ)ᵀ*A*coordinateRotation i j θ) i i=
      Real.cos θ^2*A i i+Real.sin θ^2*A j j+
        (Real.sin θ*Real.cos θ)*(A i j+A j i) := by
  have hleft (a b : ι) (h : i≠a) : ((Matrix.single a b (1:ℝ)*A) : Matrix ι ι ℝ) i i=0 :=
    Matrix.single_mul_apply_of_ne (1:ℝ) a b i i h A
  have hright (a b : ι) (h : i≠b) : ((A*Matrix.single a b (1:ℝ)) : Matrix ι ι ℝ) i i=0 :=
    Matrix.mul_single_apply_of_ne (1:ℝ) a b i i h A
  simp only [coordinateRotation,Matrix.transpose_add,Matrix.transpose_sub,
    Matrix.transpose_smul,Matrix.transpose_one,Matrix.transpose_single,
    add_mul,sub_mul,mul_add,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one]
  simp only [Matrix.single_mul_mul_single]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [Matrix.single_mul_apply_same,Matrix.mul_single_apply_same,
    hleft j j hij,hleft j i hij,hright j j hij,hright i j hij]
  simp [Matrix.single,Ne.symm hij]
  ring

theorem coordinateRotation_diagonal_other (A : Matrix ι ι ℝ) (i j k : ι)
    (hki : k≠i) (hkj : k≠j) (θ : ℝ) :
    ((coordinateRotation i j θ)ᵀ*A*coordinateRotation i j θ) k k=A k k := by
  have hleft (a b : ι) (h : k≠a) : ((Matrix.single a b (1:ℝ)*A) : Matrix ι ι ℝ) k k=0 :=
    Matrix.single_mul_apply_of_ne (1:ℝ) a b k k h A
  have hright (a b : ι) (h : k≠b) : ((A*Matrix.single a b (1:ℝ)) : Matrix ι ι ℝ) k k=0 :=
    Matrix.mul_single_apply_of_ne (1:ℝ) a b k k h A
  simp only [coordinateRotation,Matrix.transpose_add,Matrix.transpose_sub,
    Matrix.transpose_smul,Matrix.transpose_one,Matrix.transpose_single,
    add_mul,sub_mul,mul_add,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one]
  simp only [Matrix.single_mul_mul_single]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [hleft i i hki,hleft j j hkj,hleft i j hki,hleft j i hkj,
    hright i i hki,hright j j hkj,hright i j hkj,hright j i hki]
  simp [Matrix.single,Ne.symm hki,Ne.symm hkj]

/-- The exact one-rotation step of the printed constant-diagonal algorithm. -/
theorem coordinateRotation_set_diagonal (A : Matrix ι ι ℝ) (i j : ι) (hij : i≠j)
    {m : ℝ} (hlo : A j j≤m) (hhi : m≤A i i) :
    ∃ θ∈Icc (0:ℝ) (Real.pi/2),
      ((coordinateRotation i j θ)ᵀ*A*coordinateRotation i j θ) i i=m := by
  let f := fun θ : ℝ => Real.cos θ^2*A i i+Real.sin θ^2*A j j+
    (Real.sin θ*Real.cos θ)*(A i j+A j i)
  have hc : Continuous f := by dsimp only [f]; fun_prop
  have h0 : f 0=A i i := by simp [f]
  have hπ : f (Real.pi/2)=A j j := by simp [f]
  obtain ⟨θ,hθ,he⟩ := intermediate_value_Icc' (by positivity : (0:ℝ)≤Real.pi/2)
    hc.continuousOn (show m∈Icc (f (Real.pi/2)) (f 0) by rw [hπ,h0]; exact ⟨hlo,hhi⟩)
  exact ⟨θ,hθ,(coordinateRotation_diagonal A i j hij θ).trans he⟩

end
end PersymmetricExtremals.Finite
