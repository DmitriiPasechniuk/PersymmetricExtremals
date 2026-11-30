import Mathlib.Data.Int.DivMod
import Mathlib.Tactic

/-! The parity decomposition of the lattice `ℤ × ℤ` used in the theta duplication formulas.
Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.SineContinuum

/--
The even/odd rotation of the integer lattice used in theta duplication.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
def thetaLattice : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2.1+p.2.2+(p.1.val:ℤ),p.2.1-p.2.2)
  invFun p := (⟨(p.1+p.2)%2 |>.toNat,by omega⟩,(p.1+p.2)/2,(p.1-p.2)/2)
  left_inv p := by
    obtain ⟨r,u,v⟩ := p
    apply Prod.ext
    · apply Fin.ext
      simp only
      have hr := r.isLt
      omega
    · apply Prod.ext <;> simp only <;> have hr := r.isLt <;> omega
  right_inv p := by
    obtain ⟨m,n⟩ := p
    apply Prod.ext <;> simp only <;> omega

end PersymmetricExtremals.Chains.SineContinuum
