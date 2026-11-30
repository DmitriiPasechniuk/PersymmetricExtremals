import PersymmetricExtremals.Finite.CosineEnvelopeDerivative
import PersymmetricExtremals.Finite.CosineReflection

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set Metric Polynomial
noncomputable section

/-- The Volterra argument bounds the model polynomial on a spectral-variable disc. -/
theorem cosine_model_endpoint_disk {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) (B : ℝ) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ m : Fin (n+1), (m.val:ℝ)≤((n:ℝ)+1)/2+1 →
      ∀ y : ℝ, |y-topNode n γ d| *((n:ℝ)+1)^2≤B →
      let P := modelPolynomial n γ d hγ hd m
      let N := (n:ℝ)+1
      (∀ z∈closedBall (y:ℂ) (1/N^2), ‖P.eval₂ (algebraMap ℝ ℂ) z‖≤C*N^γ) ∧
      |P.eval y|≤C*N^γ ∧ |P.derivative.eval y|≤C*N^(2+γ) := by
  obtain ⟨K,hK,hVolterra⟩ := cosine_volterra_small_polynomials hγ hd (B+1)
  obtain ⟨G,hG,hGround,_⟩ := cosine_uniform_ground hγ hd
  let C := K*G
  refine ⟨C,mul_pos hK hG,?_⟩
  intro n m hm y hy
  let P := modelPolynomial n γ d hγ hd m
  let N := (n:ℝ)+1
  let M := (m.val:ℝ)+1
  let ρ := 1/N^2
  let t : ℂ := topNode n γ d
  let c : ℂ := y
  let Q := P.map (algebraMap ℝ ℂ)
  have hN : 0<N := by dsimp only [N]; positivity
  have hM : 0<M := by dsimp only [M]; positivity
  have hρ : 0<ρ := div_pos zero_lt_one (sq_pos_of_pos hN)
  have hmN : m.val≤n := Nat.le_of_lt_succ m.isLt
  have hMN : M≤N := by dsimp only [M,N]; exact_mod_cast Nat.succ_le_succ hmN
  have hR : (m.val:ℝ)≤((n:ℝ)+1)/2+2 := by linarith only [hm]
  have hu : 0<ground n γ d hγ hd m :=
    (by positivity : 0<G⁻¹*M^γ).trans_le (hGround n m hR).1
  have hTop : ‖complexModelValue n hγ hd m.val t‖≤G*N^γ := by
    rw [show complexModelValue n hγ hd m.val t=(ground n γ d hγ hd m:ℂ) from
        complexModelValue_top hγ hd m,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hu]
    exact (hGround n m hR).2.trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hM.le hMN hγ.le) hG.le)
  have hDisc (z : ℂ) (hz : z∈closedBall c ρ) : ‖Q.eval z‖≤C*N^γ := by
    have hz' : ‖z-c‖≤ρ := by simpa only [mem_closedBall,dist_eq_norm] using hz
    have hYC : ‖c-t‖=|y-topNode n γ d| := by
      dsimp only [c,t]
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hPert : ‖z-t‖*M^2≤B+1 := by
      have hTriangle : ‖z-t‖≤ρ+|y-topNode n γ d| := by
        rw [show z-t=(z-c)+(c-t) by ring]
        exact (norm_add_le _ _).trans (add_le_add hz' hYC.le)
      calc
        _ ≤ (ρ+|y-topNode n γ d|)*N^2 :=
          mul_le_mul hTriangle (pow_le_pow_left₀ hM.le hMN 2) (sq_nonneg _) (by positivity)
        _ = |y-topNode n γ d| *N^2+1 := by dsimp only [ρ]; field_simp [hN.ne']; ring
        _ ≤ _ := add_le_add hy (le_refl (1:ℝ))
    have hBound := ((hVolterra n m.val hmN hR z hPert).1 m.val le_rfl).trans
      (mul_le_mul_of_nonneg_left hTop hK.le)
    change ‖complexModelValue n hγ hd m.val z‖≤K*(G*N^γ) at hBound
    rw [complexModelValue_eq_polynomial hγ hd m z] at hBound
    change ‖(P.map (algebraMap ℝ ℂ)).eval z‖≤_
    rw [Polynomial.eval_map]
    exact hBound.trans_eq (by dsimp only [C]; ring)
  refine ⟨?_,?_,?_⟩
  · intro z hz
    simpa only [P,Q,Polynomial.eval_map] using hDisc z hz
  · have h := hDisc c (mem_closedBall_self hρ.le)
    rw [show Q.eval c=((P.eval y:ℝ):ℂ) by
      dsimp only [c,Q]
      rw [Polynomial.eval_map,show (y:ℂ)=(algebraMap ℝ ℂ) y from rfl,Polynomial.eval₂_hom]
      rfl,
      Complex.norm_real,Real.norm_eq_abs] at h
    exact h
  · have hDiff : Differentiable ℂ Q.eval := fun z => (Q.hasDerivAt z).differentiableAt
    have hDeriv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      hρ hDiff.diffContOnCl (fun z hz => hDisc z (sphere_subset_closedBall hz))
    rw [(Q.hasDerivAt c).deriv] at hDeriv
    have hMap : Q.derivative.eval c=((P.derivative.eval y:ℝ):ℂ) := by
      dsimp only [Q,c]
      rw [Polynomial.derivative_map,Polynomial.eval_map,show (y:ℂ)=(algebraMap ℝ ℂ) y from rfl,
        Polynomial.eval₂_hom]
      rfl
    rw [hMap,Complex.norm_real,Real.norm_eq_abs] at hDeriv
    exact hDeriv.trans_eq (by
      dsimp only [ρ]
      rw [div_div_eq_mul_div,div_one,rpow_add hN,Real.rpow_two]
      ring)

/-- Reflection preserves absolute values of the model polynomial and of its spectral derivative. -/
theorem cosine_model_reflection_abs {γ d : ℝ} (hγ : 0<γ) (hd : 0<d)
    {n : ℕ} (m : Fin (n+1)) (y : ℝ) :
    let p := modelPolynomial n γ d hγ hd m
    let q := modelPolynomial n d γ hd hγ m
    |p.eval y|=|q.eval (-y)| ∧ |p.derivative.eval y|=|q.derivative.eval (-y)| := by
  let p := modelPolynomial n γ d hγ hd m
  let q := modelPolynomial n d γ hd hγ m
  let s := (-1:ℝ)^m.val
  have hs : |s|=1 := by dsimp only [s]; rw [abs_pow,abs_neg,abs_one,one_pow]
  have hEq : p.eval=(fun t : ℝ => s*q.eval (-t)) := funext (modelPolynomial_swap hd hγ m)
  have hQ : HasDerivAt (fun t : ℝ => s*q.eval (-t))
      (s*(q.derivative.eval (-y)*(-1))) y :=
    ((q.hasDerivAt (-y)).comp y (hasDerivAt_neg y)).const_mul s
  rw [← hEq] at hQ
  have hD := (p.hasDerivAt y).unique hQ
  constructor
  · rw [show p.eval y=s*q.eval (-y) from congrFun hEq y,abs_mul,hs,one_mul]
  · rw [hD,abs_mul,abs_mul,hs,abs_neg,abs_one,one_mul,mul_one]

end
end PersymmetricExtremals.Finite.CosineModel
