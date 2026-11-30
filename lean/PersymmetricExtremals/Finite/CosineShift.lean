import PersymmetricExtremals.Finite.CosineModel

namespace PersymmetricExtremals.Finite.CosineModel

noncomputable section

open Real

variable {n : ℕ} {γ d : ℝ}

/-- Removing a vertex and replacing the left parameter by `γ+1`
keeps the sine lattice fixed. -/
theorem step_shift : step n (γ+1) d = step (n+1) γ d := by
  unfold step size
  push_cast
  ring_nf

private theorem sine_shift (s : ℝ) : sine n (γ+1) d s = sine (n+1) γ d s := by
  rw [sine, step_shift, sine]

private theorem center_shift : center (γ+1) d = center γ d + 1/2 := by
  unfold center
  ring

private theorem shifted_sine_products (x y t : ℝ) :
    sin (x+t) * sin (y+t) - sin (x-t) * sin (y-t) =
      sin (x+y) * sin (2*t) := by
  rw [sin_two_mul]
  simp only [sin_add, sin_sub]
  ring

private theorem shifted_diagonal_angles (a t u b : ℝ)
    (ha : sin a ≠ 0) (hleft : sin (a-b) ≠ 0) (hright : sin (a+b) ≠ 0) :
    (sin (a+u) * sin (a+t) - sin (a-t-2*b) * sin (a-u-2*b)) /
        (sin (a-b) * sin a) +
      (sin (a-t) * sin (a-u) - sin (a+u+2*b) * sin (a+t+2*b)) /
        (sin a * sin (a+b)) =
      4 * sin b * sin (u+t+2*b) := by
  have h₁ := shifted_sine_products (a-b+(u-t)/2) (a-b-(u-t)/2) ((u+t+2*b)/2)
  have h₂ := shifted_sine_products (a+b+(u-t)/2) (a+b-(u-t)/2) ((u+t+2*b)/2)
  have h₁' :
      sin (a+u) * sin (a+t) - sin (a-t-2*b) * sin (a-u-2*b) =
        sin (2*(a-b)) * sin (u+t+2*b) := by
    convert h₁ using 4 <;> ring
  have h₂' :
      sin (a+u+2*b) * sin (a+t+2*b) - sin (a-t) * sin (a-u) =
        sin (2*(a+b)) * sin (u+t+2*b) := by
    convert h₂ using 4 <;> ring
  rw [h₁', show sin (a-t) * sin (a-u) - sin (a+u+2*b) * sin (a+t+2*b) =
    -(sin (a+u+2*b) * sin (a+t+2*b) - sin (a-t) * sin (a-u)) by ring, h₂',
    sin_two_mul, sin_two_mul]
  have hc : cos (a-b) - cos (a+b) = 2*sin a*sin b := by
    rw [cos_sub, cos_add]
    ring
  field_simp [ha, hleft, hright]
  linear_combination
    2 * sin (u+t+2*b) * hc

theorem shifted_diagonal (hγ : 0 < γ) (hd : 0 < d) {m : ℕ} (hm : m ≤ n) :
    (B (n+1) γ d m + C (n+1) γ d (m+1)) / 2 =
      topNode (n+1) γ d - topNode n (γ+1) d + (B n (γ+1) d m + C n (γ+1) d m) / 2 := by
  let h := step (n+1) γ d
  let v := center γ d
  let a := (m+v+1/2)*h
  let b := h/2
  let t := (v-1/2)*h
  let u := (γ-v)*h
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) ≤ m := by positivity
  have hs (r : ℝ) (hr₁ : 0 < r) (hr₂ : r < size (n+1) γ d) :
      sin (r*h) ≠ 0 := (sine_pos hγ hd hr₁ hr₂).ne'
  have hleft : sin (a-b) ≠ 0 := by
    rw [show a-b = (m+v)*h by dsimp [a,b]; ring]
    apply hs <;> dsimp [v,center,size] <;> push_cast <;> linarith
  have hmid : sin a ≠ 0 := by
    dsimp only [a]
    apply hs <;> dsimp [v,center,size] <;> push_cast <;> linarith
  have hright : sin (a+b) ≠ 0 := by
    rw [show a+b = (m+v+1)*h by dsimp [a,b]; ring]
    apply hs <;> dsimp [v,center,size] <;> push_cast <;> linarith
  have hb : B (n+1) γ d m = sin (a+u)*sin (a+t)/(sin (a-b)*sin a) := by
    unfold B sine
    dsimp only
    unfold a b t u v h
    congr 3 <;> ring
  have hc : C (n+1) γ d (m+1) = sin (a-t)*sin (a-u)/(sin a*sin (a+b)) := by
    unfold C sine
    dsimp only
    push_cast
    unfold a b t u v h center
    congr 3 <;> ring
  have hb' : B n (γ+1) d m =
      sin (a+u+2*b)*sin (a+t+2*b)/(sin a*sin (a+b)) := by
    unfold B
    dsimp only
    simp only [center_shift, sine, step_shift]
    unfold a b t u v h
    congr 3 <;> ring
  have hc' : C n (γ+1) d m =
      sin (a-t-2*b)*sin (a-u-2*b)/(sin (a-b)*sin a) := by
    unfold C
    dsimp only
    simp only [center_shift, sine, step_shift]
    unfold a b t u v h center
    congr 3 <;> ring
  have htop : topNode (n+1) γ d - topNode n (γ+1) d =
      2 * sin b * sin (u+t+2*b) := by
    rw [topNode, topNode, step_shift, cos_sub_cos, show (γ * step (n+1) γ d +
      (γ+1)*step (n+1) γ d)/2 = u+t+2*b by dsimp [u,t,b,v,h]; ring,
      show (γ * step (n+1) γ d - (γ+1)*step (n+1) γ d)/2 = -b by dsimp [b,h]; ring,
      sin_neg]
    ring
  rw [hb, hc, hb', hc', htop]
  have hdiag := shifted_diagonal_angles a t u b hmid hleft hright
  rw [sub_div, sub_div] at hdiag
  linarith only [hdiag]

theorem shifted_offdiagonal (hγ : 0 < γ) (hd : 0 < d) {m : ℕ} (hm : m < n) :
    C (n+1) γ d (m+1) * B (n+1) γ d (m+1) =
      B n (γ+1) d m * C n (γ+1) d (m+1) := by
  have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m+1 ≤ n from hm)
  have hm₀ : (0 : ℝ) ≤ m := by positivity
  let S := sine (n+1) γ d
  let v := center γ d
  have hs (r : ℝ) (hr₁ : 0 < r) (hr₂ : r < size (n+1) γ d) :
      S r ≠ 0 := (sine_pos hγ hd hr₁ hr₂).ne'
  have h₁ : S (m+v+1/2) ≠ 0 := by
    apply hs <;> dsimp [v,center,size] <;> push_cast <;> linarith
  have h₂ : S (m+v+1) ≠ 0 := by
    apply hs <;> dsimp [v,center,size] <;> push_cast <;> linarith
  have h₃ : S (m+v+1+1/2) ≠ 0 := by
    apply hs <;> dsimp [v,center,size] <;> push_cast <;> linarith
  unfold B C
  dsimp only
  simp only [sine_shift, center_shift]
  push_cast
  change S (m+1) * S (m+1+d-1/2) /
      (S (m+1+v-1/2) * S (m+1+v)) *
      (S (m+1+γ+1/2) * S (m+1+2*v) / (S (m+1+v) * S (m+1+v+1/2))) =
    S (m+(γ+1)+1/2) * S (m+2*(v+1/2)) /
      (S (m+(v+1/2)) * S (m+(v+1/2)+1/2)) *
      (S (m+1) * S (m+1+d-1/2) /
        (S (m+1+(v+1/2)-1/2) * S (m+1+(v+1/2))))
  rw [show (m:ℝ)+1+v-1/2 = m+v+1/2 by ring, show (m:ℝ)+1+v = m+v+1 by ring,
    show (m:ℝ)+(γ+1)+1/2 = m+1+γ+1/2 by ring,
    show (m:ℝ)+2*(v+1/2) = m+1+2*v by ring,
    show (m:ℝ)+(v+1/2) = m+v+1/2 by ring,
    show (m:ℝ)+v+1/2+1/2 = m+v+1 by ring,
    show (m:ℝ)+1+(v+1/2)-1/2 = m+v+1 by ring,
    show (m:ℝ)+1+(v+1/2) = m+v+1+1/2 by ring]
  -- The remaining factors agree after commuting the two numerators.
  field_simp [h₁, h₂, h₃]

end
end PersymmetricExtremals.Finite.CosineModel
