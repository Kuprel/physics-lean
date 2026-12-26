import math.DropletHarmonics

/-!
# Pulling the droplet symplectic form back to Fourier planes

We take the reduced sign-kernel form of Maoz and Rychkov, eqs.
(3.17) and (3.18), as input. The sign integral is split at its
jump. Positive modes are tangent to the area constraint.
-/
namespace Theory.Droplet.Edge
noncomputable section
set_option autoImplicit false
open Real intervalIntegral

def primitive (f : ℝ → ℝ) (t : ℝ) :=
  (∫ φ in (0:ℝ)..t, f φ) - ∫ φ in t..2*π, f φ

def pairing (f g : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..2*π, f t * primitive g t

def form (η : ℝ) (f g : ℝ → ℝ) := (pairing f g - pairing g f) / (32*π*η)

def planck (N : ℕ) : ℝ := 1/(2*N)

variable {q p N : ℕ}

theorem sign_wave (hq : 0 < q) (x y t : ℝ) :
    primitive (wave q x y) t = 2/q * (2*y + wave q (-y) x t) := by
  have h := wave_cont q x y
  have w := integral_add_adjacent_intervals (h.intervalIntegrable 0 t)
    (h.intervalIntegrable (μ := MeasureTheory.volume) t (2*π))
  rw [wave_mean hq] at w
  rw [primitive,eq_neg_of_add_eq_zero_right w,sub_neg_eq_add]
  have n : (q:ℝ) ≠ 0 := by positivity
  unfold wave
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),integral_const_mul,integral_const_mul,
    integral_comp_mul_left cos n,integral_comp_mul_left sin n,integral_cos,integral_sin,
    mul_zero,sin_zero,cos_zero,smul_eq_mul,smul_eq_mul]
  ring

theorem wave_pair (hq : 0 < q) (hp : 0 < p) (x y u v : ℝ) :
    pairing (wave q x y) (wave p u v) =
      if q = p then (8*π/q)*(y*u-x*v) else 0 := by
  have e (t : ℝ) : wave q x y t * primitive (wave p u v) t =
      2/p * (2*v*wave q x y t + wave q x y t * wave p (-v) u t) := by
    rw [sign_wave hp]
    ring
  rw [pairing,funext e,integral_const_mul,integral_add
    (f := fun t => 2*v*wave q x y t) (g := fun t => wave q x y t * wave p (-v) u t)
    ((continuous_const.mul (wave_cont q x y)).intervalIntegrable _ _)
    (((wave_cont q x y).mul (wave_cont p (-v) u)).intervalIntegrable _ _),
    integral_const_mul,wave_mean hq,orthogonal hq]
  split
  · subst p
    ring
  ring

theorem planes (hq : 0 < q) (hp : 0 < p) (η x y u v : ℝ) :
    form η (wave q x y) (wave p u v) =
      if q = p then (y*u-x*v)/(2*η*q) else 0 := by
  rw [form,wave_pair hq hp,wave_pair hp hq]
  by_cases e : q = p
  · subst p
    simp only [ite_true]
    have := Real.pi_ne_zero
    by_cases z : η = 0
    · simp [z]
    field_simp
    ring
  simp [e,Ne.symm e]

theorem orthogonal_modes (hq : 0 < q) (hp : 0 < p) (d : q ≠ p) (η x y u v : ℝ) :
    form η (wave q x y) (wave p u v) = 0 := by
  rw [planes hq hp,ite_eq_right d]

theorem on_plane (hn : 0 < N) (hq : 0 < q) (x y u v : ℝ) :
    form (planck N) (wave q x y) (wave q u v) = (N:ℝ)/q * (y*u-x*v) := by
  rw [planes hq hq,ite_eq_left rfl,planck]
  field_simp

def poisson (N q : ℕ) : ℝ :=
  -(form (planck N) (wave q 1 0) (wave q 0 1))⁻¹

theorem bracket (hn : 0 < N) (hq : 0 < q) : poisson N q = (q:ℝ)/N := by
  rw [poisson,on_plane hn hq]
  simp

/-- The two inverse vectors paired with an arbitrary tangent give dx and dy. -/
theorem dual_vectors (hn : 0 < N) (hq : 0 < q) (u v : ℝ) :
    form (planck N) (wave q 0 (poisson N q)) (wave q u v) = u ∧
    form (planck N) (wave q (-(poisson N q)) 0) (wave q u v) = v := by
  rw [on_plane hn hq,on_plane hn hq,bracket hn hq]
  constructor <;> field_simp <;> ring

end
end Theory.Droplet.Edge
