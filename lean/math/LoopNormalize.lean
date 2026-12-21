import math.LoopCurve
import math.LoopCharts

/-!
# Fixing the subtraction by three reference loops

Take physical side lengths (1,1), (2,1) and (1,2). Subtract their
affine interpolant on each lattice. This cancels any previous
constant and linear terms exactly.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

open Set UnsolvedTargets.Infrared

def reference (f : ℕ → ℕ → ℝ) (d : ℕ) : Counter :=
  ⟨f (2*d) d + f d (2*d) - 3*f d d,(f d d - f (2*d) d)/d,(f d d - f d (2*d))/d⟩

def calibrate (p : Loops) (v n : ℕ) := reference (logTable p v n) (p.denominator n)

def subtractPlane (g : ℕ → ℕ → ℝ) (d i j : ℕ) :=
  g i j - g d d + (1 - coord d i)*(g (2*d) d - g d d) +
    (1 - coord d j)*(g d (2*d) - g d d)

theorem reference_eq {d : ℕ} (e : 0 < d) (f : ℕ → ℕ → ℝ) (c : Counter) (i j : ℕ) :
    (reference f d).apply f i j = subtractPlane (c.apply f) d i j := by
  unfold reference subtractPlane Counter.apply coord
  dsimp only
  push_cast
  field_simp
  ring

theorem reference_zero {d : ℕ} (e : 0 < d) (f : ℕ → ℕ → ℝ) :
    let g := (reference f d).apply f
    g d d = 0 ∧ g (2*d) d = 0 ∧ g d (2*d) = 0 := by
  dsimp only [reference,Counter.apply]
  push_cast
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

theorem tick_one (d : ℕ) : tickAt d 1 = d := by simp [tickAt]

theorem tick_two (d : ℕ) : tickAt d 2 = 2*d := by
  rw [tickAt,show 2*(d:ℝ) = ((2*d:ℕ):ℝ) by push_cast; rfl,Nat.floor_natCast]

variable {X : Type*} {l : Filter X} {d : X → ℕ} {B A : ℝ}
  {f : X → ℕ → ℕ → ℝ} {c : X → Counter}

theorem rationalValues.reference_limits (m : Tendsto d l atTop)
    (v : rationalValues l d (fun p => (c p).apply (f p)) B) (b : 2 < B) (a : A ≤ B) :
    rationalValues l d (fun p => (reference (f p) (d p)).apply (f p)) A := by
  intro r s u w
  have i : ((1:ℚ):ℝ) ∈ Ioo 0 B := by norm_num; linarith
  have j : ((2:ℚ):ℝ) ∈ Ioo 0 B := by norm_num; exact b
  obtain ⟨_,x⟩ := v 1 1 i i
  obtain ⟨_,y⟩ := v 2 1 j i
  obtain ⟨_,z⟩ := v 1 2 i j
  obtain ⟨_,k⟩ := v r s ⟨u.1,u.2.trans_le a⟩ ⟨w.1,w.2.trans_le a⟩
  simp only [Rat.cast_one,Rat.cast_ofNat,tick_one,tick_two] at x y z
  have e := ((k.sub x).add (((tick_limit m u.1).const_sub 1).mul (y.sub x))).add
    (((tick_limit m w.1).const_sub 1).mul (z.sub x))
  refine ⟨_,e.congr' ?_⟩
  filter_upwards [m.eventually (eventually_gt_atTop 0)] with p h
  exact (reference_eq h (f p) (c p) _ _).symm

end
end Theory.LoopBounds
