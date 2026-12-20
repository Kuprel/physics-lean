import math.EventSphericalProfile

/-!
# Locating an orbit by the intersections of measured lines

Each record gives a line with the value of the lapse at the unobserved
squared radius. Take any two distinct slopes. Their intersection lies
strictly between the two squared radii. A dense survey therefore recovers
each individual radius, even with no prior sorting of the records.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Set Real Orbital JacobiEvolution.Coupled

variable {E : Type*}

def crossing (u v : Snapshot) := (intercept v - intercept u)/(slope u - slope v)

def lower (P : E → Snapshot) (i : E) :=
  {z : ℝ | ∃ j, slope (P i) < slope (P j) ∧ z = crossing (P j) (P i)}

def radiusSq (P : E → Snapshot) (i : E) := sSup (lower P i)

/-- A partial data set. Radius, orientation and time are latent variables. -/
structure Fits (P : E → Snapshot) (G : Exterior) where
  x : E → ℝ
  outer : ∀ i, G.p < x i
  good : ∀ i, Full.Good (P i)
  seen : ∀ i, ∃ t, Seen (P i) (G.site (x i) (outer i)) t

namespace Fits
variable {P : E → Snapshot} {G : Exterior} (f : Fits P G)

theorem slope_eq (i : E) : slope (P i) = G.A (f.x i) := by
  obtain ⟨_,h⟩ := f.seen i
  exact (h.line (f.good i)).1

theorem intercept_eq (i : E) : intercept (P i) = G.Q (f.x i) := by
  obtain ⟨_,h⟩ := f.seen i
  exact (h.line (f.good i)).2.2.trans (G.site_q _)

theorem inside (i : E) : G.h ≤ f.x i := (G.hp.trans (f.outer i)).le

theorem order {i j : E} :
    slope (P j) < slope (P i) ↔ f.x i < f.x j := by
  rw [f.slope_eq,f.slope_eq]
  exact G.anti.lt_iff_gt (f.inside j) (f.inside i)

theorem bracket {i j : E} (h : slope (P j) < slope (P i)) :
    f.x i < crossing (P i) (P j) ∧ crossing (P i) (P j) < f.x j := by
  have u := f.order.mp h
  obtain ⟨b,c⟩ := G.strict_support (f.inside i) u
  rw [← G.contact (f.x j)] at b
  rw [← G.contact (f.x i)] at c
  unfold Exterior.line at b c
  rw [crossing,lt_div_iff₀ (sub_pos.mpr h),div_lt_iff₀ (sub_pos.mpr h),
    f.intercept_eq,f.intercept_eq,f.slope_eq,f.slope_eq]
  constructor <;> linarith

/-- The selected radii can be dense without including every orbit. -/
def Dense : Prop := ∀ a b, G.p ≤ a → a < b → ∃ i, f.x i ∈ Ioo a b

variable (d : f.Dense)
include d

theorem lower_ne (i : E) : (lower P i).Nonempty := by
  obtain ⟨j,b⟩ := d G.p _ le_rfl (f.outer i)
  exact ⟨_,j,f.order.mpr b.2,rfl⟩

theorem lower_limit (i : E) : IsLUB (lower P i) (f.x i) := by
  constructor
  · rintro _ ⟨j,h,rfl⟩
    exact (f.bracket h).2.le
  · intro y hy
    by_contra! n
    have m : max y G.p < f.x i := max_lt n (f.outer i)
    obtain ⟨j,h⟩ := d _ _ (le_max_right _ _) m
    have a := f.order.mpr h.2
    have b : crossing (P j) (P i) ≤ y := hy ⟨j,a,rfl⟩
    exact (not_lt.mpr b) (((le_max_left _ _).trans_lt h.1).trans (f.bracket a).1)

theorem location (i : E) : radiusSq P i = f.x i :=
  (f.lower_limit d i).csSup_eq (f.lower_ne d i)

theorem radius (i : E) : √(radiusSq P i) = (G.site (f.x i) (f.outer i)).r := by
  rw [f.location d]
  rfl

end Fits
end
end Theory.EventGeometry.Spherical
