import math.WilsonEnvelope

/-!
# Two-sided comparison by radial masses

If the local mass of one solution dominates the other on the
whole future interval, a weighted Wronskian has a fixed sign.
-/
namespace Theory.RadialShell
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

open WilsonInvariant
variable {A B : Data} {t s : ℝ}

def wronskian (A B : Data) (t : ℝ) := t^7*(A.X t * B.Y t - A.Y t * B.X t)

theorem wronskian_diff (A B : Data) (p : 0 < t) :
    HasDerivAt (wronskian A B) (t^7 * (A.Y t * B.L t - A.L t * B.Y t)) t := by
  convert ((hasDerivAt_id' t).pow 7).mul
    (((A.dx t p).mul (B.dy t p)).sub ((A.dy t p).mul (B.dx t p))) using 1 <;> try rfl
  norm_num
  field_simp
  ring

theorem wronskian_anti (p : 0 < s) (h : ∀ t, s ≤ t → B.localMass t ≤ A.localMass t) :
    AntitoneOn (wronskian A B) (Ici s) := by
  refine falling_from (d:=fun r => r^7*(A.Y r*B.L r-A.L r*B.Y r))
    (fun _ a => wronskian_diff A B (p.trans_le a)) ?_
  intro t q
  have u := p.trans_le q
  rw [← A.mass_eq u,← B.mass_eq u]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply sub_nonpos.mpr
  rw [← mul_assoc,mul_comm (A.Y t)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (B.mass_nonneg _) (h t q) 2) (A.pos _ u).le) (B.pos _ u).le

theorem wronskian_pos (p : 0 < s) (d : Tendsto A.Y atTop (𝓝 0))
    (h : ∀ t, s ≤ t → B.localMass t ≤ A.localMass t) :
    0 ≤ wronskian A B s := by
  have a := d.mul_const (-(s^7*B.X s))
  rw [zero_mul] at a
  apply le_of_tendsto a
  filter_upwards [eventually_ge_atTop s] with t q
  have u := p.trans_le q
  refine le_trans ?_ (wronskian_anti p h (mem_Ici.mpr le_rfl) q q)
  have w := mul_le_mul_of_nonneg_left (B.weighted_bound p q) (A.pos _ u).le
  rw [wronskian]
  linarith only [w,mul_nonneg (by positivity : 0 ≤ t^7)
    (mul_nonneg (A.down _ u) (B.pos _ u).le)]

theorem compare_slopes (p : 0 < s) (d : Tendsto A.Y atTop (𝓝 0))
    (h : ∀ t, s ≤ t → B.localMass t ≤ A.localMass t) :
    B.X s/B.Y s ≤ A.X s/A.Y s := by
  rw [div_le_div_iff₀ (B.pos _ p) (A.pos _ p),mul_comm (B.X s)]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (wronskian_pos p d h) (pow_pos p 7))

theorem compare_values (p : 0 < s) (d : Tendsto A.Y atTop (𝓝 0))
    (h : ∀ t, s ≤ t → B.localMass t ≤ A.localMass t) :
    AntitoneOn (fun t => A.Y t/B.Y t) (Ici s) := by
  refine falling_from (d:=fun r => (-A.X r*B.Y r - A.Y r*(-B.X r))/(B.Y r)^2)
    (fun r a => (A.dy _ (p.trans_le a)).div (B.dy _ (p.trans_le a)) (B.pos _ (p.trans_le a)).ne') ?_
  intro t q
  have u := p.trans_le q
  have y := compare_slopes u d (B:=B) (fun r w => h r (q.trans w))
  rw [div_le_div_iff₀ (B.pos _ u) (A.pos _ u)] at y
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [y]) (sq_nonneg _)

end
end Theory.RadialShell
