import math.DropletProjection
import math.DropletHamiltonian
import math.FluxSequence

/-!
# The edge Hamiltonian and the binary area charge agree

The same two-dimensional density used by the field equations has
the area and inertia appearing in the one-dimensional edge action.
-/
namespace Theory.Droplet.Edge
noncomputable section
set_option autoImplicit false
open Real MeasureTheory

variable {u : ℝ → ℝ} {N q : ℕ} {x y : ℝ}

theorem binary (u : ℝ → ℝ) (z : ℂ) : ink u z = 0 ∨ ink u z = 1 := by
  by_cases e : z ∈ region u <;> simp [ink,e]

theorem solves (h : Continuous u) :
    Equations (signed (surface (ink u))) (first (ink u)) (second (ink u)) :=
  Droplet.equations (ink_integrable h)

theorem integrate_period {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (p : Function.Periodic g (2*π)) :
    (∫ t in (-π)..π, g t) = ∫ t in (0:ℝ)..2*π, g t := by
  simpa only [show -π + 2*π = π by ring,zero_add] using p.intervalIntegral_add_eq (-π) 0

theorem ink_area (h : Continuous u) (p : Function.Periodic u (2*π)) (a : ∀ t, 0 ≤ u t) :
    (∫ z, ink u z) = area u := by
  have v := rays h (continuous_const (y := (1:ℝ)))
  simp only [smul_eq_mul,mul_one,integral_id,Real.sq_sqrt (a _),ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] at v
  rw [v,intervalIntegral.integral_div,integrate_period p,area]

theorem ink_inertia (h : Continuous u) (p : Function.Periodic u (2*π)) (a : ∀ t, 0 ≤ u t) :
    Flux.inertia (ink u) = (∫ t in (0:ℝ)..2*π, u t ^ 2) / 4 := by
  have c : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
  have e (t : ℝ) : (∫ r in (0:ℝ)..√(u t), r • ‖Complex.polarCoord.symm (r,t)‖^2) =
      u t ^ 2 / 4 := by
    have s (r : ℝ) : r • ‖Complex.polarCoord.symm (r,t)‖^2 = r^3 := by
      rw [Complex.norm_polarCoord_symm,smul_eq_mul,sq_abs]
      ring
    rw [funext s,integral_pow]
    norm_num
    rw [show √(u t)^4 = (√(u t)^2)^2 by ring,Real.sq_sqrt (a t)]
  rw [Flux.inertia,rays h c,funext e,intervalIntegral.integral_div,
    integrate_period (g := fun t => u t ^ 2) (fun t => congrArg (· ^ 2) (p t))]

theorem profile_cont (q : ℕ) (x y : ℝ) : Continuous (profile q x y) :=
  continuous_const.add (wave_cont q x y)

theorem profile_period (q : ℕ) (x y : ℝ) : Function.Periodic (profile q x y) (2*π) := by
  intro t
  rw [profile,profile,period q x y t]

theorem area_constraint (hq : 0 < q) (s : |x| + |y| < 1/2) :
    (∫ z, ink (profile q x y) z) = π := by
  rw [ink_area (profile_cont _ _ _) (profile_period _ _ _) (fun t => (inside q s t).le),
    fixed_area hq]

theorem charge (hn : 0 < N) (hq : 0 < q) (s : |x| + |y| < 1/2) :
    (N:ℝ) * Flux.charge (Flux.cell N) (ink (profile q x y)) = excess N q x y := by
  rw [Flux.charge,Flux.cell,ink_inertia (profile_cont _ _ _) (profile_period _ _ _)
    (fun t => (inside q s t).le),mode_square hq,Flux.vacuum_inertia,hamiltonian hn hq]
  have := pi_pos
  field_simp
  ring

theorem small_period (hq : 0 < q) (x y : ℝ) : Function.Periodic (profile q x y) (2*π/q) := by
  intro t
  rw [profile,profile,wave,wave,mul_add,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0),
    cos_add_two_pi,sin_add_two_pi]

theorem point_ne (hq : 2 ≤ q) : point (2*π/q) ≠ 1 := by
  have a : 2*π/q ≤ π := by
    rw [div_le_iff₀ (by positivity),mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) pi_pos.le
  have d := cos_lt_cos_of_nonneg_of_le_pi le_rfl a (by positivity)
  rw [cos_zero] at d
  intro e
  have b := congrArg Complex.re e
  simp [point,-Complex.ofReal_cos,-Complex.ofReal_sin] at b
  exact d.ne b

theorem line_shift (r t d : ℝ) :
    Complex.polarCoord.symm (r,t+d) = point d * Complex.polarCoord.symm (r,t) := by
  simp only [point,Complex.polarCoord_symm_apply,Complex.ofReal_cos,Complex.ofReal_sin,
    Complex.ofReal_one,one_mul,← Complex.exp_mul_I,Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

theorem dipole_zero (hq : 2 ≤ q) (x y : ℝ) : Flux.dipole (ink (profile q x y)) = 0 := by
  let d := 2*π/q
  let g := ray (fun z : ℂ => z) (profile q x y)
  have k (t : ℝ) : g (t+d) = point d * g t := by
    have p : profile q x y (t+d) = profile q x y t := small_period (by omega) x y t
    simp only [g,ray,radial,p,line_shift,
      ← intervalIntegral.integral_const_mul]
    simp only [Complex.real_smul]
    congr 1
    funext r
    ring
  have h : Function.Periodic g (2*π) := by
    intro t
    simp only [g,ray,radial,profile_period q x y t,line_shift]
    simp [point]
  have s := h.intervalIntegral_add_eq (-π+d) (-π)
  rw [show -π+d+2*π = π+d by ring,show -π+2*π = π by ring,
    ← intervalIntegral.integral_comp_add_right g] at s
  simp_rw [k] at s
  rw [intervalIntegral.integral_const_mul] at s
  rw [Flux.dipole,rays (profile_cont q x y) continuous_id']
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr (point_ne hq))
  rw [sub_mul,one_mul]
  exact sub_eq_zero.mpr s

end
end Theory.Droplet.Edge
