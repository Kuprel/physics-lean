import Mathlib
import math.Irreducible

/-!
# A radial profile at positive separation

The large-distance limit may be arbitrarily slow. Only continuity,
monotonicity, and decay to zero are imposed on the open half-line.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
def radius (a x : ℝ) := Real.sqrt (a^2 + x^2)

structure Profile (F : ℝ → ℝ) : Prop where
  continuous : ContinuousOn F (Ioi 0)
  nonneg : ∀ t, 0 < t → 0 ≤ F t
  anti : AntitoneOn F (Ioi 0)
  decay : Tendsto F atTop (𝓝 0)

variable {F : ℝ → ℝ} {a b t x y : ℝ}

theorem time_le (a x : ℝ) : a ≤ radius a x := by
  rw [radius]
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs a) ▸
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := a^2) (sq_nonneg x))) :
      |a| ≤ Real.sqrt (a^2+x^2))

theorem positive (p : 0 < a) (x : ℝ) : 0 < radius a x := p.trans_le (time_le _ _)

theorem radius_sq (a x : ℝ) : radius a x ^ 2 = a^2 + x^2 := Real.sq_sqrt (by positivity)

theorem zero (p : 0 ≤ a) : radius a 0 = a := by simp [radius,Real.sqrt_sq p]

theorem even (a x : ℝ) : radius a |x| = radius a x := by simp [radius]

theorem comm (a x : ℝ) : radius a x = radius x a := by rw [radius,radius,add_comm]

theorem exchange (a x y : ℝ) : radius (radius a x) y = radius (radius a y) x := by
  change Real.sqrt (radius a x ^ 2 + y^2) = Real.sqrt (radius a y ^ 2 + x^2)
  rw [radius_sq,radius_sq,add_right_comm]

theorem collapse (a x y : ℝ) : radius (radius a x) y = radius a (radius x y) := by
  change Real.sqrt (radius a x ^ 2 + y^2) = Real.sqrt (a^2 + radius x y ^ 2)
  rw [radius_sq,radius_sq,add_assoc]

theorem increasing (p : 0 ≤ a) (w : a ≤ b) (x : ℝ) : radius a x ≤ radius b x := by
  unfold radius
  gcongr

theorem large (a : ℝ) : Tendsto (radius a) atTop atTop :=
  tendsto_atTop_mono (fun x => (time_le x a).trans_eq (comm x a)) tendsto_id

theorem late (x : ℝ) : Tendsto (fun t => radius t x) atTop atTop :=
  tendsto_atTop_mono (fun t => time_le t x) tendsto_id

theorem radius_deriv (p : 0 < a) (x : ℝ) :
    HasDerivAt (radius a) (x / radius a x) x := by
  have z : 0 < a^2+x^2 := by positivity
  have d := (((hasDerivAt_id' x).pow 2).const_add (a^2)).sqrt z.ne'
  simp only [Nat.cast_ofNat,show 2-1 = (1:ℕ) by rfl,pow_one,mul_one] at d
  unfold radius
  convert d using 1 <;> try rfl
  simp only [Pi.pow_apply]
  ring

def diff (F : ℝ → ℝ) (a b x : ℝ) := F (radius a x) - F (radius b x)

theorem Profile.slice (c : Profile F) (p : 0 < a) : Continuous (fun x => F (radius a x)) :=
  c.continuous.comp_continuous (by unfold radius; fun_prop) (fun x => positive p x)

theorem Profile.drop_cont (c : Profile F) (p : 0 < a) (q : 0 < b) :
    Continuous (diff F a b) := (c.slice p).sub (c.slice q)

theorem Profile.drop_pos (c : Profile F) (p : 0 < a) (l : a ≤ b) (x : ℝ) :
    0 ≤ diff F a b x :=
  sub_nonneg.mpr (c.anti (positive p x) (positive (p.trans_le l) x) (increasing p.le l x))

theorem Profile.drop_even (F : ℝ → ℝ) (a b x : ℝ) : diff F a b |x| = diff F a b x := by
  rw [diff,diff,even,even]

end
end Theory.RadialTrace
