import math.WilsonSpatialFloor
import math.WilsonPowerBarrier

/-!
# Sharpness of the spatial floor under the scalar hypotheses

Adding the harmonic inverse sixth power leaves the two Laplacians
and the leading short-distance amplitude unchanged. This gives a
scalar example attaining the limiting coefficient 216/5. No Wilson
realization of these scalar data is assumed or constructed.
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant.PowerBarrier
noncomputable section
open Set Filter Topology Data

private theorem harmonic {r : ℝ} (p : 0 < r) :
    HasDerivAt (fun t : ℝ => 1 / t^6) (-(6/r^7)) r ∧
      HasDerivAt (fun t : ℝ => 6 / t^7) (-(7/r * (6/r^7))) r := by
  constructor
  · apply ((hasDerivAt_const r (1:ℝ)).div ((hasDerivAt_id' r).pow 6)
      (pow_ne_zero _ p.ne')).congr_deriv
    norm_num
    field_simp
  apply ((hasDerivAt_const r (6:ℝ)).div ((hasDerivAt_id' r).pow 7)
    (pow_ne_zero _ p.ne')).congr_deriv
  norm_num
  field_simp

def withTail : Data where
  Y r := exampleData.Y r + 1/r^6
  X r := exampleData.X r + 6/r^7
  L := exampleData.L
  B := exampleData.B
  Z := exampleData.Z
  pos := by
    intro r p
    exact add_pos (exampleData.pos _ p) (by positivity)
  down := by
    intro r p
    exact add_nonneg (exampleData.down _ p) (by positivity)
  subharmonic := exampleData.subharmonic
  gram := by
    intro r p
    exact (exampleData.gram _ p).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (exampleData.second_pos p))
  dy := by
    intro r p
    apply ((exampleData.dy r p).add (harmonic p).1).congr_deriv
    ring
  dx := by
    intro r p
    apply ((exampleData.dx r p).add (harmonic p).2).congr_deriv
    ring
  dl := exampleData.dl
  db := exampleData.db

theorem tail_second (r : ℝ) (p : 0 < r) : 0 < withTail.second r := by
  simp only [second,withTail,exampleData]
  positivity

theorem tail_rate {r : ℝ} (p : 0 < r) :
    withTail.curvatureRate r = (8 + 144/(72+42*r^2))/r := by
  simp only [curvatureRate,third,second,withTail,exampleData]
  field_simp
  ring

theorem tail_decreasing : AntitoneOn withTail.curvatureRate (Ioi 0) := by
  intro x p y q h
  have a := mem_Ioi.mp p
  have b := mem_Ioi.mp q
  rw [tail_rate a,tail_rate b]
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) a h)
  apply div_le_div_of_nonneg_right _ b.le
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le h 2) (by norm_num)))

theorem tail_index {r : ℝ} (p : 0 < r) :
    withTail.widthIndex r = 8 + 16/(8+6*r^2) := by
  simp only [widthIndex,radialK,radialQ,withTail,exampleData]
  field_simp
  ring

theorem tail_short : Tendsto (fun r => r^8 * withTail.Y r) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have k : Tendsto (fun r : ℝ => 1+r^2) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have v : Tendsto (fun r : ℝ => r) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (v.pow 2).const_add 1
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin] with r b
  have p := mem_Ioi.mp b
  simp only [withTail,exampleData]
  field_simp

private theorem fraction_zero (a b c : ℝ) (p : 0 < c) :
    Tendsto (fun r : ℝ => a/(b+c*r^2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop p))

theorem tail_zero : Tendsto withTail.curvatureRate atTop (𝓝 0) :=
  (((fraction_zero 144 72 42 (by norm_num)).const_add 8).div_atTop tendsto_id).congr'
    ((eventually_gt_atTop (0:ℝ)).mono fun _ h => (tail_rate h).symm)

theorem tail_eight : Tendsto withTail.widthIndex atTop (𝓝 8) := by
  have k := (fraction_zero 16 8 6 (by norm_num)).const_add 8
  rw [add_zero] at k
  exact k.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ h => (tail_index h).symm)

theorem spatial_floor_sharp {T : ℕ → ℝ} (a : Tendsto T atTop atTop) :
    Tendsto (fun n => T n * withTail.doublingDefect (T n) 1) atTop (𝓝 (216/5)) := by
  have k := withTail.relative_defect tail_second tail_decreasing (m:=0)
    (fun r p => (withTail.curvatureRate_pos (tail_second r p) p).le) le_rfl a
    (tail_zero.comp a) (S:=fun _ => 1) (Eventually.of_forall fun _ => zero_lt_one)
    (tendsto_const_nhds.div_atTop a)
  have j := k.mul (tail_eight.comp a)
  rw [show (27/5:ℝ)*8 = 216/5 by norm_num] at j
  apply j.congr'
  filter_upwards [a.eventually (eventually_gt_atTop 0)] with n p
  have v := withTail.width_eight tail_second tail_decreasing p
  exact div_mul_cancel₀ _ (by dsimp; linarith only [v])

end
end Theory.WilsonInvariant.PowerBarrier

#print axioms Theory.WilsonInvariant.PowerBarrier.spatial_floor_sharp
