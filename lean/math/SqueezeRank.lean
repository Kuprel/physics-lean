import Mathlib
import math.Irreducible

/-!
# Dependence of a normalized squeezing probability on colour

At a fixed positive pulse area the return probability is strictly
decreasing in the number of colours. The argument uses the strict
decrease of log(cosh x)/x² on the positive half-line.
-/
namespace Theory.Squeezing
noncomputable section
set_option autoImplicit false
open Real Set

def contrast (x : ℝ) := 2 * log (cosh x) - x * (sinh x / cosh x)

theorem contrast_rate (x : ℝ) :
    HasDerivAt contrast ((sinh x * cosh x - x) / cosh x ^ 2) x := by
  have d := hasDerivAt_cosh x
  have n := (cosh_pos x).ne'
  refine (((d.log n).const_mul 2).sub
    ((hasDerivAt_id' x).mul ((hasDerivAt_sinh x).div d n))).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  linear_combination -x * cosh_sq_sub_sinh_sq x

theorem contrast_pos {x : ℝ} (h : 0 < x) : 0 < contrast x := by
  have m : StrictMonoOn contrast (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun y _ => (contrast_rate y).continuousAt.continuousWithinAt
    intro y hy
    rw [interior_Ici,mem_Ioi] at hy
    have a := self_lt_sinh_iff.mpr (show 0 < 2*y by positivity)
    rw [sinh_two_mul] at a
    rw [(contrast_rate y).deriv]
    exact div_pos (by linarith) (pow_pos (cosh_pos y) 2)
  simpa [contrast] using m (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h

def scaledLog (x : ℝ) := log (cosh x) / x ^ 2

theorem scaledLog_rate {x : ℝ} (h : 0 < x) :
    HasDerivAt scaledLog (-contrast x / x ^ 3) x := by
  refine (((hasDerivAt_cosh x).log (cosh_pos x).ne').div
    ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 h.ne')).congr_deriv ?_
  unfold contrast
  have c := cosh_pos x
  norm_num
  field_simp

theorem scaledLog_decreases : StrictAntiOn scaledLog (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun _ h => (scaledLog_rate h).continuousAt.continuousWithinAt
  intro x h
  have p : 0 < x := interior_subset h
  rw [(scaledLog_rate p).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (contrast_pos p)) (by positivity)

def argument (D : ℕ) (a : ℝ) := a / √(2*D)
def survival (D : ℕ) (a : ℝ) := (cosh (argument D a) ^ D)⁻¹

theorem survival_pos (D : ℕ) (a : ℝ) : 0 < survival D a :=
  inv_pos.mpr (pow_pos (cosh_pos _) _)

theorem survival_log {D : ℕ} {a : ℝ} (d : 0 < D) (h : 0 < a) :
    log (survival D a) = -(a^2/2) * scaledLog (argument D a) := by
  rw [survival,log_inv,log_pow,scaledLog,argument,div_pow,sq_sqrt (by positivity)]
  have p : 0 < (D:ℝ) := by exact_mod_cast d
  field_simp

theorem survival_decreases {D E : ℕ} {a : ℝ} (d : 0 < D) (e : D < E) (h : 0 < a) :
    survival E a < survival D a := by
  have q : (D:ℝ) < E := by exact_mod_cast e
  have p : 0 < (D:ℝ) := by exact_mod_cast d
  have b : argument E a < argument D a := by
    apply div_lt_div_of_pos_left h (by positivity)
    exact sqrt_lt_sqrt (by positivity) (by linarith)
  have z : 0 < E := d.trans e
  have u := scaledLog_decreases (show 0 < argument E a by unfold argument; positivity)
    (show 0 < argument D a by unfold argument; positivity) b
  rw [← log_lt_log_iff (survival_pos _ _) (survival_pos _ _),
    survival_log (d.trans e) h,survival_log d h]
  exact mul_lt_mul_of_neg_left u (neg_neg_of_pos (by positivity))

theorem survival_injective {D E : ℕ} {a : ℝ} (d : 0 < D) (e : 0 < E) (h : 0 < a) :
    survival D a = survival E a ↔ D = E := by
  refine ⟨fun v => ?_,by rintro rfl; rfl⟩
  rcases lt_trichotomy D E with g|g|g
  · exact False.elim ((survival_decreases d g h).ne v.symm)
  · exact g
  exact False.elim ((survival_decreases e g h).ne v)

end
end Theory.Squeezing
