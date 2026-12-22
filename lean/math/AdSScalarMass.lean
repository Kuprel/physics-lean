import math.AdSPartial

/-!
# Radial mass in the five-dimensional Einstein–scalar system

The radial constraint implies a positive mass derivative. It also
forces the lapse exponent to be nonpositive, A to be at most one and
the coordinate wave speed to be at least one in central proper time.
We use the mass quotient only below the conformal boundary.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Filter Topology Real

abbrev interiorRadius := Ioo (0:ℝ) (π/2)

def factor (x : ℝ) := sin x ^ 2 / cos x ^ 4
def drift (x : ℝ) := (2+2*sin x^2)/(sin x*cos x)
def energy (s : Evolution) : Field := fun z => dx s.phi z ^ 2 + s.velocity z ^ 2
def mass (s : Evolution) (t x : ℝ) := factor x * (1-s.A (t,x))
def density (s : Evolution) (t x : ℝ) := tan x^3 * s.A (t,x) * energy s (t,x)

variable {T t x : ℝ} {s : Evolution}

theorem sn (p : x ∈ interiorRadius) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi p.1 (by linarith only [p.2,pi_pos])

theorem cs (p : x ∈ Ico (0:ℝ) (π/2)) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith only [p.1,pi_pos],p.2⟩

theorem co (p : x ∈ interiorRadius) : 0 < cos x := cs ⟨p.1.le,p.2⟩

theorem coeff (p : x ∈ interiorRadius) : 0 < factor x ∧ 0 < drift x ∧ 0 < tan x := by
  have a := sn p
  have b := co p
  unfold factor drift
  rw [tan_eq_sin_div_cos]
  exact ⟨by positivity,by positivity,by positivity⟩

theorem factor_deriv (p : x ∈ interiorRadius) :
    HasDerivAt factor (drift x * factor x) x := by
  have a := sn p
  have b := co p
  have u := ((hasDerivAt_sin x).pow 2).div ((hasDerivAt_cos x).pow 4)
    (pow_ne_zero _ b.ne')
  convert u using 1 <;> try rfl
  unfold factor drift
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  linear_combination -2 * sin_sq_add_cos_sq x

theorem factor_simp (p : x ∈ interiorRadius) :
    factor x * (sin x*cos x) = tan x^3 := by
  have b := co p
  rw [factor,tan_eq_sin_div_cos]
  field_simp

variable (h : s.solves T) (u : t ∈ Icc (0:ℝ) T)
include h u

theorem pos (p : x ∈ Icc (0:ℝ) (π/2)) : 0 < s.A (t,x) :=
  ((h t u).2.2.2.1 x p).1

theorem constraints (p : x ∈ interiorRadius) :
    radial s.A t x = drift x*(1-s.A (t,x)) - sin x*cos x*s.A (t,x)*energy s (t,x) ∧
    radial s.δ t x = -sin x*cos x*energy s (t,x) :=
  ((h t u).2.2.2.2 x p).2.2

theorem wave (p : x ∈ interiorRadius) :
    temporal s.phi t x = s.speed (t,x)*s.velocity (t,x) ∧
      tan x^3 * temporal s.velocity t x = radial s.flux t x :=
  ⟨((h t u).2.2.2.2 x p).1,((h t u).2.2.2.2 x p).2.1⟩

theorem radial_balance (p : x ∈ interiorRadius) :
    drift x * factor x * (1-s.A (t,x)) - factor x * radial s.A t x = density s t x := by
  rw [(constraints h u p).1,density,← factor_simp p]
  ring

theorem mass_deriv (p : x ∈ interiorRadius) :
    HasDerivAt (mass s t) (density s t x) x := by
  rw [← radial_balance h u p,sub_eq_add_neg _ (factor x * _),← mul_neg]
  exact (factor_deriv p).mul ((space_deriv (smooth_A s) t x).const_sub 1)

theorem density_nonneg (p : x ∈ interiorRadius) : 0 ≤ density s t x := by
  have a := pos h u (Ioo_subset_Icc_self p)
  have b := (coeff p).2.2
  unfold density energy
  positivity

omit h u in
theorem mass_cont (s : Evolution) (t : ℝ) (p : x ∈ Ico (0:ℝ) (π/2)) :
    ContinuousAt (mass s t) x :=
  ((continuous_sin.continuousAt.pow 2).div (continuous_cos.continuousAt.pow 4) (pow_ne_zero 4 (cs p).ne')).mul
    (continuousAt_const.sub (space_deriv (smooth_A s) t x).continuousAt)

omit h u in
theorem inc {f g : ℝ → ℝ} (c : ContinuousOn f (Ico 0 (π/2)))
    (d : ∀ x ∈ interiorRadius, HasDerivAt f (g x) x)
    (p : ∀ x ∈ interiorRadius, 0 ≤ g x) : MonotoneOn f (Ico 0 (π/2)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ico _ _) c ?_ ?_
  · rw [interior_Ico]
    exact fun z hz => (d z hz).hasDerivWithinAt
  rw [interior_Ico]
  exact p

theorem mass_mono : MonotoneOn (mass s t) (Ico 0 (π/2)) :=
  inc (fun _ b => (mass_cont s t b).continuousWithinAt) (fun _ => mass_deriv h u)
    (fun _ => density_nonneg h u)

omit h u in
theorem center (s : Evolution) (t : ℝ) : mass s t 0 = 0 := by simp [mass,factor]

theorem A_le (p : x ∈ interiorRadius) : s.A (t,x) ≤ 1 := by
  have a := mass_mono h u (left_mem_Ico.mpr (p.1.trans p.2)) (Ioo_subset_Ico_self p) p.1.le
  rw [center,mass] at a
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right a (coeff p).1)

theorem delta_le (p : x ∈ Icc (0:ℝ) (π/2)) : s.δ (t,x) ≤ 0 := by
  have a : AntitoneOn (fun y => s.δ (t,y)) (Icc (0:ℝ) (π/2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := radial s.δ t) (convex_Icc _ _)
      (fun _ _ => (space_deriv (smooth_δ s) t _).continuousAt.continuousWithinAt)
      (fun _ _ => (space_deriv (smooth_δ s) t _).hasDerivWithinAt) ?_
    rw [interior_Icc]
    intro z hz
    rw [(constraints h u hz).2,neg_mul,neg_mul]
    have b := sn hz
    have c := co hz
    unfold energy
    exact neg_nonpos.mpr (by positivity)
  exact (a (left_mem_Icc.mpr (p.1.trans p.2)) p p.1).trans_eq (h t u).1

theorem speed_deriv (p : x ∈ interiorRadius) :
    HasDerivAt (fun y => s.speed (t,y))
      (drift x*(1-s.A (t,x))*exp (-s.δ (t,x))) x := by
  have a := (space_deriv (smooth_A s) t x).mul (space_deriv (smooth_δ s) t x).neg.exp
  convert a using 1 <;> try rfl
  rw [Pi.neg_apply,(constraints h u p).1,(constraints h u p).2]
  ring

theorem speed_mono : MonotoneOn (fun y => s.speed (t,y)) (Ico 0 (π/2)) := by
  refine inc (fun _ _ => (space_deriv (smooth_speed s) t _).continuousAt.continuousWithinAt)
    (g := fun x => drift x*(1-s.A (t,x))*exp (-s.δ (t,x))) (fun _ => speed_deriv h u) ?_
  intro z p
  exact mul_nonneg (mul_nonneg (coeff p).2.1.le (sub_nonneg.mpr (A_le h u p))) (exp_pos _).le

theorem speed_ge (p : x ∈ interiorRadius) : 1 ≤ s.speed (t,x) := by
  have a := speed_mono h u (left_mem_Ico.mpr (p.1.trans p.2)) (Ioo_subset_Ico_self p) p.1.le
  simpa only [Evolution.speed,(h t u).2.1,(h t u).1,neg_zero,exp_zero,mul_one] using a

end
end Theory.AdSConcentration
