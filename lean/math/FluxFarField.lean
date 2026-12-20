import math.FluxGiant
import math.DropletEdgeStandard

/-!
# The exact far-field multipole of two displaced circles

A holomorphic moment of each disk is its area times the value at
its center. Both translations matter. The shape factor below is
computed before choosing the displacement or inspecting a matrix.
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open MeasureTheory Topology Metric
open Filter hiding pi
open Real (pi)

def shapeFactor (s : ℝ) (q : ℕ) := outer s ^ q * (1 - (s/(1+s))^(q-1))

def far (f : ℂ → ℝ) (N q : ℕ) :=
  ((∫ z : ℂ, f z • z^q) / (pi:ℂ)) / (Edge.standard N q:ℂ)

variable {s : ℝ} {N q : ℕ}

theorem shifted_mean (c : ℂ) (R : ℝ) (q : ℕ) :
    (∫ z : ℂ in ball 0 1, (R • z+c)^q) = pi • c^q := by
  let F (z : ℂ) := (R • z+c)^q
  have d : Differentiable ℂ (fun z => F z - c^q) := by
    simp only [F,Complex.real_smul]
    fun_prop
  have a := radial_zero (fun _ => 1) d.differentiableOn (by simp [F])
  simp only [one_smul] at a
  rw [integral_sub (integrable_ball (show Continuous F by unfold F; fun_prop) _ _)
    (integrable_ball continuous_const _ _),full,sub_eq_zero] at a
  exact a

theorem disk_power (c : ℂ) {R : ℝ} (h : 0 < R) (q : ℕ) :
    (∫ z : ℂ, disk c R z • z^q) = (pi*R^2) • c^q := by
  rw [disk_change _ c h,shifted_mean,smul_smul,mul_comm]

theorem power_coefficient (hs : 0 < s) (hq : 0 < q) :
    (1+s)*(s / outer s)^q - s * outer s ^ q = -(s * shapeFactor s q) := by
  have d : s / outer s = outer s * (s / (1+s)) := by
    have a := outer_pos hs.le
    rw [← outer_sq hs.le]
    field_simp
  have e : (1+s)*(s / (1+s))^q = s * (s / (1+s))^(q-1) := by
    cases q with
    | zero => omega
    | succ r =>
      rw [Nat.succ_sub_one,pow_succ]
      field_simp
  rw [d,mul_pow,shapeFactor]
  linear_combination outer s ^ q * e

theorem hole_power (hs : 0 < s) (hq : 0 < q) (p : ℂ) :
    (∫ z : ℂ, hole s p z • z^q) = (-(pi*s*shapeFactor s q)) • p^q := by
  have c : Continuous (fun z : ℂ => z^q) := by fun_prop
  unfold hole
  simp only [Pi.sub_apply,sub_smul]
  rw [integral_sub (integrable_disk c _ _) (integrable_disk c _ _),
    disk_power _ (outer_pos hs.le),disk_power _ (Real.sqrt_pos.mpr hs),outer_sq hs.le,
    Real.sq_sqrt hs.le,shift,spot,smul_pow,smul_pow,smul_smul,smul_smul,← sub_smul]
  congr 1
  linear_combination pi * power_coefficient hs hq

theorem far_hole (hn : 0 < N) (hq : 0 < q) (p : ℂ) :
    far (hole (cell N) p) N q = -(shapeFactor (cell N) q:ℂ) * p^q / (Real.sqrt q:ℂ) := by
  rw [far,hole_power (cell_pos hn) hq,Edge.standard_eq hn hq,Complex.real_smul,cell]
  push_cast
  have n : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have b := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem far_limit (s : ℝ) (p : ℂ) (N q : ℕ) :
    Tendsto (fun Y => Edge.calibrated N q Y (hole s p)) atTop
      (𝓝 (far (hole s p) N q)) := by
  have c : Continuous (fun z : ℂ => z^q) := by fun_prop
  have d : Integrable (fun z => hole s p z • z^q) := by
    simp only [hole,Pi.sub_apply,sub_smul]
    exact (integrable_disk c _ _).sub (integrable_disk c _ _)
  have t : Integrable (fun z => (hole s p z:ℂ)) :=
    Complex.ofRealCLM.integrable_comp (hole_integrable _ _)
  have e (z : ℂ) : hole s p z • z^q = z^q * (hole s p z:ℂ) := by
    rw [Complex.real_smul,mul_comm]
  simp_rw [e] at d
  rw [far,funext e]
  exact ((Multipole.limit t q d).div_const _).div_const _

def circularPower (N q : ℕ) (a : ℝ) :=
  shapeFactor (cell N) q ^ 2 * (1-a)^q / q

theorem far_power (hn : 0 < N) (hq : 0 < q) {a : ℝ} {f : ℂ → ℝ}
    (h : Circular (cell N) a f) :
    ‖far f N q‖^2 = circularPower N q a := by
  obtain ⟨p,rfl,rfl,_⟩ := (circular_iff (cell_pos hn)).mp h
  rw [far_hole hn hq,norm_div,norm_mul,norm_neg,norm_pow,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,div_pow,mul_pow,sq_abs,sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _),circularPower,sub_sub_cancel,← pow_mul,Nat.mul_comm,pow_mul]

theorem quadratic_shape (hs : 0 < s) : shapeFactor s 2 = 1 := by
  norm_num [shapeFactor,outer_sq hs.le]
  field_simp
  ring

theorem shape_limit (hq : 2 ≤ q) :
    Tendsto (fun N => shapeFactor (cell N) q) atTop (𝓝 1) := by
  have a := cell_zero.const_add 1
  rw [add_zero] at a
  have b := (a.sqrt.pow q).mul
    (tendsto_const_nhds (x := (1:ℝ)) |>.sub ((cell_zero.div a one_ne_zero).pow (q-1)))
  simpa only [Real.sqrt_one,one_pow,zero_div,zero_pow (by omega : q-1 ≠ 0),
    sub_zero,one_mul] using! b

end
end Theory.Droplet.Flux
