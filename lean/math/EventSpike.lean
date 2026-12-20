import math.EventRisingSlope

/-!
# The central derivative is unbounded under one-sided slope control

Zero linear readings and zero jets at the finitely many other
stations are exact. Two separate tolerances control the function
and the negative part of its derivative.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (R : ℝ) (k : ι → Kernel) (s : κ → ℝ)

theorem one_sided {ε : ℝ} (e : 0 < ε) :
    ∃ f : jets R, Silent k s f ∧ f.val R = (0,1) ∧
      ∀ r, |(f.val r).1| < ε ∧ -ε < (f.val r).2 := by
  have b (n : ℕ) (r : ℝ) : |((stepBump R n).val r).1| ≤ 2 := by
    refine (step_bounds R n r).1.trans ?_
    exact div_le_self (by norm_num) (by unfold scale; simp)
  have v := vanish k s b (step_fades R) (step_center R) (half_pos e)
  obtain ⟨n,⟨i,j⟩,f,y,w,a,g⟩ := (((shrink 2).eventually_lt_const (half_pos e)).and
    ((shrink 8).eventually_lt_const (half_pos e)) |>.and v).exists
  refine ⟨f,⟨y,a⟩,w,fun r => ?_⟩
  have x := abs_lt.mp (g r).1
  have z := abs_lt.mp (g r).2
  have h := step_bounds R n r
  exact ⟨abs_lt.mpr (by constructor <;> linarith only [x,i,abs_le.mp h.1]),
    by linarith only [z,j,h.2]⟩

theorem spike {A δ ε : ℝ} (p : 0 < A) (d : 0 < δ) (e : 0 < ε) :
    ∃ f : jets R, Silent k s f ∧ f.val R = (0,A) ∧
      ∀ r, |(f.val r).1| < δ ∧ -ε < (f.val r).2 := by
  obtain ⟨g,u,z,h⟩ := one_sided R k s (lt_min (div_pos d p) (div_pos e p))
  refine ⟨A • g,u.smul A,?_,fun r => ?_⟩
  · change A • g.val R = _
    simp [z]
  change |A*(g.val r).1| < δ ∧ -ε < A*(g.val r).2
  rw [abs_mul,abs_of_pos p,mul_comm,mul_comm A]
  exact ⟨(lt_div_iff₀ p).mp ((h r).1.trans_le (min_le_left _ _)),
    (div_lt_iff₀ p).mp (by
      rw [neg_div]
      exact lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) (h r).2)⟩

end
end Theory.EventGeometry.Spherical.Radial.Perturb
