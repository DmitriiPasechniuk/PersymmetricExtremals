import PersymmetricExtremals.Finite.ConstantDiagonalRotations

/-! The printed algorithm is realized by a finite list of coordinate
rotations. Each step fixes one unfinished diagonal entry while preserving
the trace and all finished entries. At most n-1 rotations suffice.
-/
namespace PersymmetricExtremals.Finite
noncomputable section
open Real Matrix Set
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite algorithm, with its unfinished-coordinate invariant and
the number of rotations.
-/
theorem constantDiagonal_on_unfinished (S : Finset ι) :
    ∀ (A : Matrix ι ι ℝ) (m : ℝ),Matrix.trace A=(Fintype.card ι:ℝ)*m →
      (∀ k,k∉S → A k k=m) →
      ∃ L : List (Matrix ι ι ℝ),L.length≤S.card-1 ∧
        (∀ Q∈L,IsCoordinateRotation Q) ∧
        ∀ k,(L.prodᵀ*A*L.prod) k k=m := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro A m htrace houtside
    by_cases hfinished : ∀ k∈S,A k k=m
    · refine ⟨[],by simp,by simp,?_⟩
      intro k
      simp only [List.prod_nil,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
      by_cases hk : k∈S
      · exact hfinished k hk
      · exact houtside k hk
    · obtain ⟨i,hi,j,hj,hiabove,hjbelow,hij⟩ :=
        unfinished_diagonal_straddles A S m htrace houtside hfinished
      obtain ⟨θ,hθ,hfix⟩ := coordinateRotation_set_diagonal A i j hij hjbelow.le hiabove.le
      let Q := coordinateRotation i j θ
      let B := Qᵀ*A*Q
      have htraceB : Matrix.trace B=(Fintype.card ι:ℝ)*m := by
        dsimp only [B,Q]
        rw [coordinateRotation_trace A i j hij θ,htrace]
      have houtsideB : ∀ k,k∉S.erase i → B k k=m := by
        intro k hk
        by_cases hki : k=i
        · subst k
          exact hfix
        · have hkS : k∉S := by
            intro hkS
            exact hk (Finset.mem_erase.mpr ⟨hki,hkS⟩)
          have hkj : k≠j := by
            intro hkj
            exact hkS (hkj ▸ hj)
          dsimp only [B,Q]
          rw [coordinateRotation_diagonal_other A i j k hki hkj θ]
          exact houtside k hkS
      obtain ⟨L,hLen,hL,hdiag⟩ := ih (S.erase i) (Finset.erase_ssubset hi) B m htraceB houtsideB
      have hremain : 0<(S.erase i).card := Finset.card_pos.mpr
        ⟨j,Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩⟩
      have hcard := Finset.card_erase_of_mem hi
      refine ⟨Q::L,?_,?_,?_⟩
      · simp only [List.length_cons]
        omega
      · intro R hR
        rcases List.mem_cons.mp hR with hR | hR
        · subst R
          exact ⟨i,j,θ,hij,hθ,rfl⟩
        · exact hL R hR
      · intro k
        have he : (Q*L.prod)ᵀ*A*(Q*L.prod)=L.prodᵀ*B*L.prod := by
          rw [Matrix.transpose_mul]
          dsimp only [B]
          noncomm_ring
        rw [List.prod_cons,he]
        exact hdiag k

/-- The constant-diagonal case of Schur--Horn is attained by an explicit
product of at most n-1 coordinate-plane rotations, as printed.
It holds for every real matrix, in particular for the symmetric resolvent.
-/
theorem constantDiagonal_rotations [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ L : List (Matrix ι ι ℝ),L.length≤Fintype.card ι-1 ∧
      (∀ Q∈L,IsCoordinateRotation Q) ∧
      ∀ k,(L.prodᵀ*A*L.prod) k k=Matrix.trace A/(Fintype.card ι:ℝ) := by
  have hn : (Fintype.card ι:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos.ne' : Fintype.card ι≠0)
  have htrace : Matrix.trace A=(Fintype.card ι:ℝ)*(Matrix.trace A/(Fintype.card ι:ℝ)) := by
    field_simp
  simpa only [Finset.card_univ] using constantDiagonal_on_unfinished (Finset.univ : Finset ι)
    A (Matrix.trace A/(Fintype.card ι:ℝ)) htrace (by simp)

/-- Orthogonal conjugacy to the printed constant diagonal. -/
theorem exists_orthogonal_constantDiagonal [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ Q : Matrix ι ι ℝ,Qᵀ*Q=1 ∧ Q*Qᵀ=1 ∧
      ∀ k,(Qᵀ*A*Q) k k=Matrix.trace A/(Fintype.card ι:ℝ) := by
  obtain ⟨L,_,hL,hdiag⟩ := constantDiagonal_rotations A
  exact ⟨L.prod,coordinateRotation_list_orthogonal L hL,
    coordinateRotation_list_mul_transpose L hL,hdiag⟩

end
end PersymmetricExtremals.Finite
