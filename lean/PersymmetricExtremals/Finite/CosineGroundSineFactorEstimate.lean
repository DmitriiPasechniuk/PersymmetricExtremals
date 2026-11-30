import PersymmetricExtremals.Finite.CosineGroundGamma
import PersymmetricExtremals.Finite.CosineLogSine

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

variable {γ d : ℝ}

/-- The logarithmic error in replacing one four-sine factor by linear arguments. -/
theorem ground_sine_factor_log_error (hγ : 0<γ) (hd : 0<d) :
    ∃ A > (0:ℝ), ∃ n₀ : ℕ, ∀ n≥n₀, ∀ j : ℕ,
      (j:ℝ)≤((n:ℝ)+1)/2+2 →
      |log (groundSineFactor n γ d j)-log (groundLinearFactor γ d j)|≤
        A*((j:ℝ)+1)*(step n γ d)^2 := by
  let R := γ+d+2
  let A := 2*π*R^2
  have hR : 1≤R := by dsimp only [R]; linarith only [hγ,hd]
  obtain ⟨n₀,h₀⟩ := exists_nat_gt (30+6*R)
  refine ⟨A,by dsimp only [A]; positivity,n₀,?_⟩
  intro n hn j hj
  let v := center γ d
  let h := step n γ d
  let S := sine n γ d
  let t (r : ℝ) := ((j:ℝ)+r)*h
  let g (r : ℝ) := log (sin (t r)/(t r))
  let a := γ+1/2
  let b := 2*v
  let c := d+1/2
  let I := Ioc (0:ℝ) R
  have hh : 0<h := step_pos hγ hd
  have hn' : (n₀:ℝ)≤n := by exact_mod_cast hn
  have hj' : 0≤(j:ℝ) := by positivity
  have hAng : ((j:ℝ)+R)*h≤2*π/3 := by
    calc
      _ ≤ ((2/3)*size n γ d)*h := by
        apply mul_le_mul_of_nonneg_right _ hh.le
        unfold size
        linarith only [h₀,hn',hj,hγ,hd,hR]
      _ = _ := by rw [mul_assoc,size_mul_step hγ hd]; ring
  have ht (r : ℝ) (hr : r∈I) : 0<t r ∧ t r≤((j:ℝ)+R)*h :=
    ⟨mul_pos (add_pos_of_nonneg_of_pos hj' hr.1) hh,
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hr.2) hh.le⟩
  have hSin (r : ℝ) (hr : r∈I) : 0<S ((j:ℝ)+r) :=
    sin_pos_of_pos_of_lt_pi (ht r hr).1 ((ht r hr).2.trans_lt (hAng.trans_lt (by linarith only [pi_pos])))
  have hLog (r : ℝ) (hr : r∈I) : log (S ((j:ℝ)+r))=g r+log ((j:ℝ)+r)+log h := by
    dsimp only [g,t]
    change log (sin (((j:ℝ)+r)*h)) = _
    have hs : 0<sin (((j:ℝ)+r)*h) := hSin r hr
    have ha : 0<((j:ℝ)+r)*h := (ht r hr).1
    rw [log_div hs.ne' ha.ne',log_mul (add_pos_of_nonneg_of_pos hj' hr.1).ne' hh.ne']
    ring
  have hI1 : (1:ℝ)∈I := ⟨zero_lt_one,hR⟩
  have hIA : a∈I := by dsimp only [I,a,R]; constructor <;> linarith only [hγ,hd]
  have hIB : b∈I := by dsimp only [I,b,v,center,R]; constructor <;> linarith only [hγ,hd]
  have hIC : c∈I := by dsimp only [I,c,R]; constructor <;> linarith only [hγ,hd]
  have hPair (p q : ℝ) (hp : p∈I) (hq : q∈I) :
      |g p-g q|≤π*R^2*((j:ℝ)+1)*h^2 := by
    have hD := log_sine_div_angle_difference (ht p hp).1 (ht q hq).1 hAng (ht p hp).2 (ht q hq).2
    have hPQ : |p-q|≤R := abs_le.mpr ⟨by linarith only [hp.1,hq.2],by linarith only [hp.2,hq.1]⟩
    have hjR : (j:ℝ)+R≤R*((j:ℝ)+1) := by
      have H := mul_nonneg (sub_nonneg.mpr hR) hj'
      nlinarith only [H]
    change |g p-g q|≤π*R^2*((j:ℝ)+1)*h^2
    rw [show t p-t q=(p-q)*h by dsimp only [t]; ring,abs_mul,abs_of_pos hh] at hD
    calc
      _ ≤ π*(((j:ℝ)+R)*h)*(|p-q| * h) := hD
      _ ≤ π*(R*((j:ℝ)+1)*h)*(R*h) := by
        apply mul_le_mul _ (mul_le_mul_of_nonneg_right hPQ hh.le) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjR hh.le) pi_pos.le
      _ = _ := by ring
  have hHS : groundSineFactor n γ d j = S ((j:ℝ)+a)*S ((j:ℝ)+b)/(S ((j:ℝ)+1)*S ((j:ℝ)+c)) := by
    dsimp only [groundSineFactor,a,b,c,v,S]
    rw [add_assoc (j:ℝ) γ,add_assoc (j:ℝ) d]
  have hHL : groundLinearFactor γ d j =
      ((j:ℝ)+a)*((j:ℝ)+b)/(((j:ℝ)+1)*((j:ℝ)+c)) := by
    dsimp only [groundLinearFactor,a,b,c,v]
    rw [add_assoc (j:ℝ) γ,add_assoc (j:ℝ) d]
  have hp (r : ℝ) (hr : r∈I) : ((j:ℝ)+r)≠0 := (add_pos_of_nonneg_of_pos hj' hr.1).ne'
  have hEq : log (groundSineFactor n γ d j)-log (groundLinearFactor γ d j) =
      (g a-g 1)+(g b-g c) := by
    rw [hHS,hHL,log_div (mul_ne_zero (hSin a hIA).ne' (hSin b hIB).ne')
      (mul_ne_zero (hSin 1 hI1).ne' (hSin c hIC).ne'),
      log_mul (hSin a hIA).ne' (hSin b hIB).ne',log_mul (hSin 1 hI1).ne' (hSin c hIC).ne',
      log_div (mul_ne_zero (hp a hIA) (hp b hIB)) (mul_ne_zero (hp 1 hI1) (hp c hIC)),
      log_mul (hp a hIA) (hp b hIB),log_mul (hp 1 hI1) (hp c hIC),
      hLog a hIA,hLog b hIB,hLog 1 hI1,hLog c hIC]
    ring
  rw [hEq]
  calc
    _ ≤ |g a-g 1|+|g b-g c| := abs_add_le _ _
    _ ≤ π*R^2*((j:ℝ)+1)*h^2+π*R^2*((j:ℝ)+1)*h^2 := add_le_add (hPair _ _ hIA hI1) (hPair _ _ hIB hIC)
    _ = _ := by dsimp only [A,h]; ring

end
end PersymmetricExtremals.Finite.CosineModel
