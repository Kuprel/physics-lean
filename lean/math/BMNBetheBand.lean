import math.BMNBetheAcceleration

/-!
# A second-order band energy from the momentum deviation
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def bandSecond (J n : ℕ) (d : ℝ) :=
  velocity J (angle J n) * acceleration J n d +
    ((J:ℝ)/π)^2*mixSlope (angle J n)*displacement J n^2

theorem band_diff (J : ℕ) (x a : ℝ) :
    band J x - band J a = ((J:ℝ)/π)^2 * (x-a)*sinc (x-a)*sin (x+a) := by
  rw [band,band,waveNumber,waveNumber,mul_assoc _ (x-a),sinc_identity,sin_sub,sin_add]
  linear_combination ((J:ℝ)/π)^2*(sin a^2*(sin_sq_add_cos_sq x) -
    sin x^2*(sin_sq_add_cos_sq a))

variable {J n : ℕ} {d : ℝ}

theorem band_expansion (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1) :
    First (fun g => (band J (branchRoot J n d g)-firstCoeff J n)/g)
      (displacement J n * velocity J (angle J n)) (bandSecond J n d) := by
  let a := angle J n
  let x := branchRoot J n d
  have k := root_first hn h hd
  have m : First (fun g => x g-a) 0 (displacement J n) :=
    ⟨by simpa [a,x] using k.value.sub_const (angle J n),by simpa [a,x] using k.rate⟩
  have q := m.comp sinc_deriv
  have r := (k.add (First.const a)).comp (hasDerivAt_sin (a+a))
  have f := (((First.const (((J:ℝ)/π)^2)).mul (second_root hn h hd)).mul q).mul r
  have u : First (fun g => (band J (x g)-firstCoeff J n)/g)
      (((J:ℝ)/π)^2*displacement J n*sin (a+a))
      (((J:ℝ)/π)^2 * acceleration J n d * sin (a+a) +
        ((J:ℝ)/π)^2 * displacement J n * (displacement J n * cos (a+a))) := by
    simp only [sinc_zero,zero_mul,mul_zero,zero_add,add_zero,mul_one] at f
    refine f.congr (Eventually.of_forall ?_)
    intro g
    dsimp only [a,x]
    rw [← band_eq J n,band_diff]
    ring
  rw [sin_add,cos_add] at u
  convert u using 1
  · unfold velocity a
    ring
  unfold bandSecond velocity mixSlope a
  ring

end
end Theory.PlaneWave.Bethe
