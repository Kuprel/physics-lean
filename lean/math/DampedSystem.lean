import math.DampedParticle
import math.DampedDifferences

/-!
# Positive differences at every order on a fixed mass shell

Adjoin reciprocal time powers of the value and its negative
derivative. Negative differentiation sends each of these functions
to a nonnegative linear combination of the same family.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell
variable {t m s : ℝ} {k n : ℕ}

def divide (k : ℕ) (f : ℝ → ℝ) (t : ℝ) := f t/t^k

theorem divide_diff {f : ℝ → ℝ} {x : ℝ} (p : 0 < t)
    (d : HasDerivAt f (-x) t) (k : ℕ) :
    HasDerivAt (divide k f) (-(x/t^k + k * divide (k+1) f t)) t := by
  have e : HasDerivAt (fun r => r^k) ((k:ℝ)*t^k/t) t := by
    refine ((hasDerivAt_id' t).pow k).congr_deriv ?_
    cases k with
    | zero => simp
    | succ u => rw [pow_succ,Nat.succ_sub_one]; field_simp
  refine (d.div e (pow_ne_zero k p.ne')).congr_deriv ?_
  rw [divide,pow_succ]
  field_simp
  ring

theorem wave_step (q : 0 ≤ m) (k : ℕ) (p : 0 < t) :
    HasDerivAt (divide k (wave m))
      (-(divide k (flux m) t + k * divide (k+1) (wave m) t)) t :=
  divide_diff p (wave_diff p q) k

theorem flux_step (q : 0 ≤ m) (k : ℕ) (p : 0 < t) :
    HasDerivAt (divide k (flux m))
      (-(m^2 * divide k (wave m) t + 35/4 * divide (k+2) (wave m) t +
        k * divide (k+1) (flux m) t)) t := by
  refine (divide_diff p (flux_diff p q) k).congr_deriv ?_
  simp only [divide,pow_add]
  ring

theorem signs (q : 0 ≤ m) (n k : ℕ) :
    Sign n (divide k (wave m)) ∧ Sign n (divide k (flux m)) := by
  induction n generalizing k with
  | zero =>
    exact ⟨start fun _ p => div_nonneg (wave_pos p q).le (by positivity),
      start fun _ p => div_nonneg (flux_pos p q).le (by positivity)⟩
  | succ n ih =>
    refine ⟨?_,?_⟩
    · exact ((ih k).2.add ((ih (k+1)).1.scale (Nat.cast_nonneg k))).step
        (fun _ p => wave_step q k p)
    exact ((((ih k).1.scale (sq_nonneg m)).add
      ((ih (k+2)).1.scale (by norm_num : (0:ℝ) ≤ 35/4))).add
      ((ih (k+1)).2.scale (Nat.cast_nonneg k))).step (fun _ p => flux_step q k p)

theorem wave_positive (q : 0 ≤ m) : Positive (wave m) := by
  refine all_signs (fun n => ?_) (fun _ p => (wave_diff p q).continuousAt)
  have a : divide 0 (wave m) = wave m := by ext; simp [divide]
  rw [← a]
  exact (signs q n 0).1

end
end Theory.DampedRadial
