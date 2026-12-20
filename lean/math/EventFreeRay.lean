import math.EventBarrier
import math.RelationalTime

/-!
# Outgoing rays below the critical angular momentum

The affine parameter is the integral of the reciprocal radial speed.
Inverting it gives one increasing radius covering the entire open
exterior, with no claim about an emission from inside the horizon.
-/
namespace Theory.EventGeometry.Orbital.Ray
noncomputable section
open Real Set Filter Topology

structure Clear (m E L : ℝ) : Prop where
  mass : 0 < m
  energy : 0 < E
  gap : L^2 < 27*m^2*E^2

def speed (m E L x : ℝ) := √(E^2 - Orbit.potential m 0 L x)
def duration (m E L x : ℝ) := ∫ s in (3*m)..x, (speed m E L s)⁻¹
def window (m E L : ℝ) := duration m E L '' Ioi (2*m)
def radius (m E L : ℝ) := Function.invFunOn (duration m E L) (Ioi (2*m))

namespace Clear
variable {m E L x t : ℝ} (h : Clear m E L)
include h

theorem positive (u : x ∈ Ioi (2*m)) : 0 < x := by linarith [mem_Ioi.mp u,h.mass]

theorem strict (u : x ∈ Ioi (2*m)) : Orbit.potential m 0 L x < E^2 := by
  have p := h.mass
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 27*m^2 by positivity)
  have e : Orbit.potential m 0 L x = L^2 * barrier m x := by
    rw [Orbit.potential,barrier]; ring
  rw [e,mul_left_comm]
  exact (mul_le_of_le_one_right (sq_nonneg L) (maximum p (h.positive u)).1).trans_lt h.gap

theorem speed_pos (u : x ∈ Ioi (2*m)) : 0 < speed m E L x :=
  sqrt_pos.mpr (sub_pos.mpr (h.strict u))

theorem speed_sq (u : x ∈ Ioi (2*m)) :
    (speed m E L x)^2 = E^2 - Orbit.potential m 0 L x :=
  sq_sqrt (sub_nonneg.mpr (h.strict u).le)

theorem slope (u : x ∈ Ioi (2*m)) :
    HasDerivAt (speed m E L) (-Orbit.slope m 0 L x / (2 * speed m E L x)) x :=
  (((Orbit.derivatives (h.positive u) m 0 L).1).const_sub (E^2)).sqrt
    (sub_pos.mpr (h.strict u)).ne'

theorem rate (u : x ∈ Ioi (2*m)) :
    HasDerivAt (duration m E L) (speed m E L x)⁻¹ x := by
  have c : ContinuousOn (fun y => (speed m E L y)⁻¹) (Ioi (2*m)) :=
    fun y hy => ((h.slope hy).continuousAt.inv₀ (h.speed_pos hy).ne').continuousWithinAt
  have sub := (convex_Ioi (2*m)).isPreconnected.ordConnected.uIcc_subset
    (show 3*m ∈ Ioi (2*m) by rw [mem_Ioi]; linarith [h.mass]) u
  exact intervalIntegral.integral_hasDerivAt_right (c.mono sub).intervalIntegrable
    (c.stronglyMeasurableAtFilter isOpen_Ioi _ u) (isOpen_Ioi.continuousOn_iff.mp c u)

theorem mono : StrictMonoOn (duration m E L) (Ioi (2*m)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ u => (h.rate u).continuousAt.continuousWithinAt)
  intro y u
  rw [(h.rate (interior_subset u)).deriv]
  exact inv_pos.mpr (h.speed_pos (interior_subset u))

theorem open_window : IsOpen (window m E L) :=
  JacobiEvolution.Relational.open_range isOpen_Ioi (convex_Ioi _)
    (fun _ u => (h.rate u).continuousAt.continuousWithinAt) h.mono

theorem window_convex : Convex ℝ (window m E L) :=
  ((convex_Ioi _).isPreconnected.image _ (fun _ u =>
    (h.rate u).continuousAt.continuousWithinAt)).convex

theorem cover : radius m E L '' window m E L = Ioi (2*m) :=
  h.mono.injOn.invFunOn_image (Subset.refl _)

theorem dr (u : t ∈ window m E L) :
    HasDerivAt (radius m E L) (speed m E L (radius m E L t)) t := by
  have g : radius m E L t ∈ Ioi (2*m) := Function.invFunOn_mem u
  have a : StrictMonoOn (radius m E L) (window m E L) := by
    have k : LeftInvOn (radius m E L) (duration m E L) (Ioi (2*m)) :=
      h.mono.injOn.leftInvOn_invFunOn
    rintro _ ⟨x,p,rfl⟩ _ ⟨y,q,rfl⟩ lt
    rw [k p,k q]
    exact (h.mono.lt_iff_lt p q).mp lt
  have c := a.continuousAt_of_image_mem_nhds (h.open_window.mem_nhds u)
    (by rw [h.cover]; exact isOpen_Ioi.mem_nhds g)
  have b : ∀ᶠ s in 𝓝 t, duration m E L (radius m E L s) = s := by
    filter_upwards [h.open_window.mem_nhds u] using fun _ v => Function.invFunOn_eq v
  simpa only [inv_inv] using!
    HasDerivAt.of_local_left_inverse c (h.rate g) (inv_ne_zero (h.speed_pos g).ne') b

end Clear
end
end Theory.EventGeometry.Orbital.Ray
