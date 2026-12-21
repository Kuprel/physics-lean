import math.WallLengths

/-!
# Comparing integrated differences across the ordered limits

The input gives the limit of the original spatial loss at moving
distances. Taking differences of three such losses gives the
autocorrelation of a sum of consecutive unit gradients.
-/
namespace Theory.WallGradient
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def traceDiff (f : ℕ → ℝ) (d k : ℕ) := f (d-k)+f (d+k)-2*f d

def average (f : ℕ → ℝ) (V : ℝ) (d k : ℕ) := traceDiff f d k / ((k:ℝ)^2*V)

variable {X : Type*}

structure Data (l : Filter X) (n : X → ℕ) (t : ℕ → ℝ) (m : ℝ)
    (Y V U : X → ℝ) (f : X → ℕ → ℝ) : Prop where
  time : Tendsto n l atTop
  late : Tendsto t atTop atTop
  pos : ∀ j, 0 < t j
  mass : 0 < m
  positive : ∀ x, 0 < Y x
  total : ∀ᶠ x in l, 0 < V x
  first : Tendsto (fun x => t (n x)*V x/Y x) l (𝓝 (7/3*m))
  next : Tendsto (fun x => t (n x)*U x/V x) l (𝓝 (27/5*m))
  values : ∀ {d : ℕ → ℕ} {s : ℝ}, Length t m d s →
    Tendsto (fun x => f x (d (n x))/Y x) l (𝓝 (1-amplitude s))

variable {l : Filter X} {n : X → ℕ} {t : ℕ → ℝ} {m s h : ℝ} {d k : ℕ → ℕ}
  {Y V U : X → ℝ} {f : X → ℕ → ℝ}
  (b : Data l n t m Y V U f)
include b

theorem Data.size (v : Length t m k h) :
    Tendsto (fun x => (k (n x):ℝ)^2*V x/Y x) l (𝓝 (7/3*h^2)) := by
  have j := ((v.square b.mass b.pos).comp b.time).mul b.first
  have p := b.mass
  rw [show h^2/m*(7/3*m) = 7/3*h^2 by field_simp] at j
  apply j.congr
  intro x
  have u := b.pos (n x)
  simp only [Function.comp_apply]
  rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ u.ne']

theorem Data.bending (v : Length t m k h) :
    Tendsto (fun x => (k (n x):ℝ)^2*U x/V x) l (𝓝 (27/5*h^2)) := by
  have j := ((v.square b.mass b.pos).comp b.time).mul b.next
  have p := b.mass
  rw [show h^2/m*(27/5*m) = 27/5*h^2 by field_simp] at j
  apply j.congr
  intro x
  have u := b.pos (n x)
  simp only [Function.comp_apply]
  rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ u.ne']

theorem Data.difference (u : Length t m d s) (v : Length t m k h) (a : h < s) :
    Tendsto (fun x => traceDiff (f x) (d (n x)) (k (n x))/Y x) l
      (𝓝 (-central amplitude s h)) := by
  have j := ((b.values (u.diff v b.mass b.pos a)).add (b.values (u.sum v))).sub
    ((b.values u).const_mul 2)
  convert j using 2
  · unfold traceDiff
    ring
  unfold central
  ring

theorem Data.average (u : Length t m d s) (v : Length t m k h) (p : 0 < h) (a : h < s) :
    Tendsto (fun x => WallGradient.average (f x) (V x) (d (n x)) (k (n x))) l (𝓝 (coarse s h)) := by
  refine ((b.difference u v a).div (b.size v) (by positivity)).congr ?_
  intro x
  unfold WallGradient.average
  exact div_div_div_cancel_right₀ (b.positive x).ne' _ _

end
end Theory.WallGradient
