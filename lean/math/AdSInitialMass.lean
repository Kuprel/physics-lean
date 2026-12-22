import math.AdSInitialBounds

/-!
# A quadratic bound in terms of the initial C² size

A radial comparison with 8 ε² sin⁴ x bounds the initial mass in every
ball. The numerical constant is a convenient upper bound. The initial
metric bound in U32 is not used in this proof.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Filter Topology Real

variable {s : Evolution} {T t x ε : ℝ} {k : ℕ}

theorem pi_bound : (π/2)^4 ≤ (7:ℝ) := by
  have e : π/2 ≤ (3.15:ℝ)/2 := by linarith [pi_lt_d2]
  exact (pow_le_pow_left₀ pi_div_two_pos.le e 4).trans (by norm_num)

theorem grad_initial (a : smallScalar s k ε) (b : 1 ≤ k) (q : 0 ≤ ε) (p : x ∈ interiorRadius) :
    |radial s.phi 0 x| ≤ 5*ε*cos x^2 := by
  have r := co p
  have v := slope_bound a b (Ioo_subset_Icc_self p)
  rw [phi_space,abs_mul,abs_of_pos (pow_pos r 3)]
  exact (mul_le_mul_of_nonneg_left v (pow_pos r 3).le).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one r.le (cos_le_one x) (by decide : 2 ≤ 3)) (by positivity))

variable (h : s.solves T)
include h

theorem mass_compare (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius)
    {B d : ℝ → ℝ} (z : B 0 = 0) (c : ContinuousOn B (Icc 0 x))
    (g : ∀ y ∈ Ioo (0:ℝ) x, HasDerivAt B (d y) y)
    (b : ∀ y ∈ Ioo (0:ℝ) x, density s t y ≤ d y) :
    mass s t x ≤ B x := by
  have e : MonotoneOn (fun y => B y - mass s t y) (Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => d y - density s t y)
      (convex_Icc _ _) (c.sub (fun _ a => (mass_cont s t ⟨a.1,a.2.trans_lt p.2⟩).continuousWithinAt)) ?_ ?_
    · rw [interior_Icc]
      exact fun y a => ((g y a).sub (mass_deriv h u ⟨a.1,a.2.trans p.2⟩)).hasDerivWithinAt
    rw [interior_Icc]
    exact fun y a => sub_nonneg.mpr (b y a)
  have l := e (left_mem_Icc.mpr p.1.le) (right_mem_Icc.mpr p.1.le) p.1.le
  dsimp only at l
  rw [z,center,sub_self] at l
  exact sub_nonneg.mp l

theorem energy_initial (u : 0 ≤ T) (a : smallScalar s k ε) (b : 2 ≤ k)
    (q : 0 ≤ ε) (p : x ∈ interiorRadius) :
    energy s (0,x) ≤ 32*ε^2*cos x^4 := by
  have z := abs_le.mp (grad_initial a (by omega) q p)
  have e := sq_le_sq' z.1 z.2
  have w := velocity_bound h u a b q (Ioo_subset_Icc_self p)
  have f := sq_le_sq' (abs_le.mp w).1 (abs_le.mp w).2
  have d := mul_le_mul_of_nonneg_right pi_bound (show 0 ≤ ε^2*cos x^4 by positivity)
  unfold energy dx
  linarith only [e,f,d]

theorem density_initial (u : 0 ≤ T) (a : smallScalar s k ε) (b : 2 ≤ k)
    (q : 0 ≤ ε) (p : x ∈ interiorRadius) :
    density s 0 x ≤ 32*ε^2*sin x^3*cos x := by
  have v := energy_initial h u a b q p
  have l := A_le h (left_mem_Icc.mpr u) p
  have g := (coeff p).2.2
  have e : 0 ≤ energy s (0,x) := by unfold energy; positivity
  have k := co p
  calc
    _ ≤ tan x^3 * 1 * energy s (0,x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (by positivity)) e
    _ ≤ tan x^3 * 1 * (32*ε^2*cos x^4) := mul_le_mul_of_nonneg_left v (by positivity)
    _ = _ := by rw [tan_eq_sin_div_cos]; field_simp

theorem ball_initial (u : 0 ≤ T) (a : smallScalar s k ε) (b : 2 ≤ k)
    (q : 0 ≤ ε) (p : x ∈ interiorRadius) :
    mass s 0 x ≤ 8*ε^2*sin x^4 := by
  apply mass_compare h (left_mem_Icc.mpr u) p (B := fun y => 8*ε^2*sin y^4)
    (d := fun y => 32*ε^2*sin y^3*cos y) (by simp) (by fun_prop)
  · intro y _
    apply (((hasDerivAt_sin y).pow 4).const_mul (8*ε^2)).congr_deriv
    push_cast
    ring
  exact fun _ r => density_initial h u a b q ⟨r.1,r.2.trans p.2⟩

theorem total_initial (u : 0 ≤ T) (a : smallScalar s k ε) (b : 2 ≤ k)
    (q : 0 ≤ ε) : total s 0 ≤ 8*ε^2 := by
  apply le_of_tendsto (total_limit h (left_mem_Icc.mpr u))
  filter_upwards [Ioo_mem_nhdsLT pi_div_two_pos] with y p
  apply (ball_initial h u a b q p).trans
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (sn p).le (sin_le_one _))

end
end Theory.AdSConcentration
