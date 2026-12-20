import math.EventFlashWidth

/-!
# An orbiting receiver

The signed angular speed of the receiver in the coordinates of a
given ray may be positive, zero or negative. Its angular offset
is specified at the time the radial light front reaches its orbit.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set

/-- Deflection and time as functions of impact parameter. The bounds
come from the radial integrals, for either of the metric families. -/
structure Travel (G : Exterior) where
  bend : ℝ → ℝ
  duration : ℝ → ℝ
  width : ℝ
  straight : bend 0 = 0
  width_pos : 0 < width
  continuous : ∀ {u}, Valid G u → ContinuousOn bend (Icc 0 u) ∧ ContinuousOn duration (Icc 0 u)
  unbounded : ∀ M : ℝ, ∃ u, Valid G u ∧ M < bend u
  comparison : ∀ {u v}, Valid G u → Valid G v → u < v →
    0 < bend v - bend u ∧ u*(bend v-bend u) < duration v-duration u ∧
      duration v-duration u < v*(bend v-bend u)
  finite : ∀ {u}, Valid G u → 0 < u → (1/u)^2 - G.A G.p ≤ width^2 / bend u ^ 2

def Flash.trace {G : Exterior} (F : Flash G) : Travel G where
  bend := angle G F.s F.o
  duration := travel G F.s F.o
  width := F.width
  straight := angle_zero _ _ _
  width_pos := F.width_pos
  continuous h := h.clear.continuous F.inner F.span.le h.1
  unbounded := F.unbounded
  comparison := F.comparison
  finite := F.finite

structure Receiver (G : Exterior) extends Travel G where
  Ω : ℝ
  slower : Ω < √(G.A G.p)

namespace Receiver
variable {G : Exterior} (R : Receiver G) {u v d e : ℝ}

def phase (u : ℝ) :=
  R.bend u - R.Ω * (R.duration u - R.duration 0)

def margin := 1 - max R.Ω 0 * limit G
def impact := Function.invFunOn R.phase (Ico 0 (limit G))
def arrival (d : ℝ) := R.duration (R.impact d)

@[simp] theorem phase_zero : R.phase 0 = 0 := by simp [phase,R.straight]

theorem margin_pos : 0 < R.margin := by
  have y := sqrt_pos.mpr (G.rising _ G.hp.le)
  rw [margin,sub_pos,limit,← div_eq_mul_inv,div_lt_iff₀ y,one_mul]
  exact max_lt R.slower y

theorem denom (h : 0 ≤ u) (k : u ≤ limit G) : 0 < 1-R.Ω*u := by
  have z := mul_le_mul (le_max_left R.Ω 0) k h (le_max_right _ _)
  exact R.margin_pos.trans_le (sub_le_sub_left z _)

theorem bound (a : Valid G u) (b : Valid G v) (w : u < v) :
    R.margin*(R.bend v-R.bend u) ≤ R.phase v-R.phase u := by
  obtain ⟨m,y,z⟩ := R.comparison a b w
  have d := (mul_nonneg a.1 m.le).trans y.le
  have t := mul_le_mul (le_max_left R.Ω 0)
    (z.le.trans (mul_le_mul_of_nonneg_right b.2.le m.le)) d (le_max_right _ _)
  unfold phase margin
  linarith only [t]

theorem strict : StrictMonoOn R.phase (Ico 0 (limit G)) := by
  intro u a v b w
  exact sub_pos.mp ((mul_pos R.margin_pos (R.comparison a b w).1).trans_le (R.bound a b w))

theorem covers (h : 0 ≤ d) : d ∈ R.phase '' Ico 0 (limit G) := by
  obtain ⟨v,b,w⟩ := R.unbounded (d/R.margin)
  have m := (div_lt_iff₀ R.margin_pos).mp w
  have t : 0 < v := lt_of_le_of_ne b.1 (by
    rintro rfl
    rw [R.straight,zero_mul] at m
    exact (not_lt.mpr h) m)
  have y := R.bound (zero_valid _) b t
  rw [R.straight,phase_zero] at y
  obtain ⟨c,l⟩ := R.continuous b
  have k : ContinuousOn R.phase (Icc 0 v) :=
    c.sub (continuousOn_const.mul (l.sub continuousOn_const))
  obtain ⟨u,p,q⟩ := intermediate_value_Icc b.1 k
    (show d ∈ Icc (R.phase 0) (R.phase v) from
      ⟨by rwa [phase_zero],by linarith only [y,m]⟩)
  exact ⟨u,⟨p.1,p.2.trans_lt b.2⟩,q⟩

theorem valid (h : 0 ≤ d) : Valid G (R.impact d) := Function.invFunOn_mem (R.covers h)
theorem solves (h : 0 ≤ d) : R.phase (R.impact d) = d := Function.invFunOn_eq (R.covers h)

theorem unique (h : 0 ≤ d) (a : Valid G u) : R.phase u = d ↔ u = R.impact d := by
  rw [← R.strict.injOn.eq_iff a (R.valid h),R.solves h]

theorem increasing (h : 0 ≤ d) (w : d < e) : R.impact d < R.impact e := by
  rw [← R.strict.lt_iff_lt (R.valid h) (R.valid (h.trans w.le)),
    R.solves h,R.solves (h.trans w.le)]
  exact w

@[simp] theorem impact_zero : R.impact 0 = 0 :=
  ((R.unique le_rfl (zero_valid _)).mp R.phase_zero).symm

end Receiver
end
end Theory.EventGeometry.Spherical.Optics
