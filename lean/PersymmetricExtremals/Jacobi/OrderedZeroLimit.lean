import PersymmetricExtremals.Jacobi.FiniteZeroStability
import PersymmetricExtremals.Bessel.OrderedApproximation

/-! The canonically ordered finite Jacobi squared zeros converge to
the complete Bessel zero sequence. All zero-stability inputs
are proved for the same polynomial family. The ordering proof
is shared with the Laguerre counterexample through `OrderedApproximation`.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- Every canonically ordered finite squared Jacobi zero converges to the corresponding Bessel spectral zero.
-/
theorem finiteSigmaAt_tendsto {a b:ℝ} (ha:-1 < a) (hb:-1 < b) (k:ℕ) :
    Tendsto (fun n:ℕ=>finiteSigmaAt a b ha hb n k) atTop
      (𝓝 (PersymmetricExtremals.Bessel.sigma a ha k)) := by
  have h:= PersymmetricExtremals.Bessel.ordered_zero_limit ha (finiteSigma a b ha hb)
    (fun n z=>normalized (a:ℂ) (b:ℂ) n (1-z/(2*(n:ℂ)^2)))
    (fun n=>⟨fun i=>(finiteSigma_properties ha hb (by have hh:=i.isLt; omega)).1 i,
      fun i j hij=>(finiteSigma_properties ha hb (by have hh:=i.isLt; omega)).2 hij⟩)
    (fun n i=>finiteSigma_is_zero ha hb (by have hh:=i.isLt; omega) i)
    (fun j e he=>finiteSigma_approximation ha hb (PersymmetricExtremals.Bessel.sigma_mem ha j) he)
    (fun _ _ hg=>finite_zero_exclusion_interval (b:=b) ha hg)
    (fun j=>scaled_injective_near_zero (b:=(b:ℂ)) (by simpa using ha) (PersymmetricExtremals.Bessel.sigma_mem ha j)) k
  exact h

end
end PersymmetricExtremals.Jacobi
