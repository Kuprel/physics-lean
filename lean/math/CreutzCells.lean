import math.ForcePotential

/-!
# Summing the microscopic Creutz ratios

The logarithm of a positive four-corner ratio for a whole physical
unit square is the sum of the individual logarithms on its d² cells.
Equivalently it is the average of the microscopic forces. The estimates
below use only the four-corner observable, before taking any limit.
-/
namespace Theory.Creutz
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.Infrared Filter Topology Finset Real

def ratio (w : ℕ → ℕ → ℝ) (i j s : ℕ) :=
  log ((w (i+s) j * w i (j+s)) / (w i j * w (i+s) (j+s)))

def delta (f : ℕ → ℕ → ℝ) (i j s : ℕ) :=
  f (i+s) j + f i (j+s) - f i j - f (i+s) (j+s)

variable {w : ℕ → ℕ → ℝ} {i j s d : ℕ}

theorem log_cell (a : 0 < w i j) (b : 0 < w (i+s) j)
    (c : 0 < w i (j+s)) (e : 0 < w (i+s) (j+s)) :
    ratio w i j s = delta (fun i j => log (w i j)) i j s := by
  rw [ratio,Real.log_div (mul_pos b c).ne' (mul_pos a e).ne',
    log_mul b.ne' c.ne',log_mul a.ne' e.ne',delta]
  ring

theorem telescope (f : ℕ → ℕ → ℝ) (i j d : ℕ) :
    (∑ r ∈ range d, ∑ t ∈ range d, delta f (i+r) (j+t) 1) = delta f i j d := by
  have e (r : ℕ) : (∑ t ∈ range d, delta f (i+r) (j+t) 1) =
      (f (i+r+1) j - f (i+r+1) (j+d)) - (f (i+r) j - f (i+r) (j+d)) := by
    have v := sum_range_sub (fun t => f (i+r) (j+t) - f (i+r+1) (j+t)) d
    refine Eq.trans (b := ∑ t ∈ range d,
      ((f (i+r) (j+(t+1)) - f (i+r+1) (j+(t+1))) -
      (f (i+r) (j+t) - f (i+r+1) (j+t)))) ?_ ?_
    · exact sum_congr rfl fun t _ => by simp only [delta,Nat.add_assoc]; ring
    rw [v,Nat.add_zero]
    ring
  simp only [e, Nat.add_assoc i _ 1]
  rw [sum_range_sub (fun r => f (i+r) j - f (i+r) (j+d)),Nat.add_zero,delta]
  ring

def positive (w : ℕ → ℕ → ℝ) (i j d : ℕ) :=
  ∀ r t : ℕ, r ≤ d → t ≤ d → 0 < w (i+r) (j+t)

theorem sum_patch (p : positive w i j d) :
    (∑ r ∈ range d, ∑ t ∈ range d, ratio w (i+r) (j+t) 1) = ratio w i j d := by
  have u := p 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have v := p d 0 le_rfl (Nat.zero_le _)
  have m := p 0 d (Nat.zero_le _) le_rfl
  simp only [Nat.add_zero] at u v m
  rw [log_cell u v m (p d d le_rfl le_rfl),← telescope]
  refine sum_congr rfl fun r hr => sum_congr rfl fun t ht => ?_
  have a := mem_range.mp hr
  have b := mem_range.mp ht
  exact log_cell (p r t a.le b.le)
    (by rw [Nat.add_assoc]; exact p _ _ a b.le)
    (by rw [Nat.add_assoc]; exact p _ _ a.le b)
    (by rw [Nat.add_assoc,Nat.add_assoc]; exact p _ _ a b)

def localForce (w : ℕ → ℕ → ℝ) (d i j : ℕ) := (d:ℝ)^2 * ratio w i j 1

theorem sum_force (p : positive w i j d) :
    (∑ r ∈ range d, ∑ t ∈ range d, localForce w d (i+r) (j+t)) =
      (d:ℝ)^2 * ratio w i j d := by
  simp only [localForce,← Finset.mul_sum,sum_patch p]

theorem squeeze (p : positive w i j d) (q : 0 < d) {A B : ℝ}
    (a : ∀ r t : ℕ, r < d → t < d → A ≤ localForce w d (i+r) (j+t))
    (b : ∀ r t : ℕ, r < d → t < d → localForce w d (i+r) (j+t) ≤ B) :
    A ≤ ratio w i j d ∧ ratio w i j d ≤ B := by
  have z : 0 < (d:ℝ)^2 := by positivity
  have c (x : ℝ) : (∑ _r ∈ range d, ∑ _t ∈ range d, x) = (d:ℝ)^2 * x := by
    simp [sq,mul_assoc]
  constructor
  · apply le_of_mul_le_mul_left _ z
    rw [← sum_force p,← c A]
    exact sum_le_sum fun r hr => sum_le_sum fun t ht => a r t (mem_range.mp hr) (mem_range.mp ht)
  apply le_of_mul_le_mul_left _ z
  rw [← sum_force p,← c B]
  exact sum_le_sum fun r hr => sum_le_sum fun t ht => b r t (mem_range.mp hr) (mem_range.mp ht)

variable (p : Loops)

def patch (R T v k : ℕ) :=
  let d := p.denominator k
  ratio (p.W v k) (R*d) (T*d) d

theorem microscopic (R T v k : ℕ) :
    p.force R T v k = localForce (p.W v k) (p.denominator k)
      (R*p.denominator k) (T*p.denominator k) := by
  simp [Loops.force,localForce,ratio]

end
end Theory.Creutz
