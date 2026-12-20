import math.RelationalTime

/-!
# Affine parameter by quadrature

For any continuous positive radial speed on an open half-line,
integrate reciprocal speed and invert. The same integral gives
coordinates with any specified continuous rate along the ray.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Filter Topology

structure PositiveSpeed (a : ℝ) (v : ℝ → ℝ) : Prop where
  positive : ∀ r > a, 0 < v r
  regular : ContinuousOn v (Ioi a)

def primitive (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ s in (a+1)..x, f s
def elapsed (a : ℝ) (v : ℝ → ℝ) := primitive a (fun x => (v x)⁻¹)
def window (a : ℝ) (v : ℝ → ℝ) := elapsed a v '' Ioi a
def radius (a : ℝ) (v : ℝ → ℝ) := Function.invFunOn (elapsed a v) (Ioi a)
def integrate (a : ℝ) (v f : ℝ → ℝ) (t : ℝ) :=
  primitive a (fun x => f x/v x) (radius a v t)

variable {a x t : ℝ} {v f : ℝ → ℝ}

theorem primitive_rate (c : ContinuousOn f (Ioi a)) (u : a < x) :
    HasDerivAt (primitive a f) (f x) x := by
  have sub := (convex_Ioi a).isPreconnected.ordConnected.uIcc_subset
    (show a+1 ∈ Ioi a from lt_add_of_pos_right a one_pos) u
  exact intervalIntegral.integral_hasDerivAt_right (c.mono sub).intervalIntegrable
    (c.stronglyMeasurableAtFilter isOpen_Ioi _ u) (isOpen_Ioi.continuousOn_iff.mp c u)

namespace PositiveSpeed
variable (h : PositiveSpeed a v)
include h

theorem rate (u : a < x) : HasDerivAt (elapsed a v) (v x)⁻¹ x :=
  primitive_rate (h.regular.inv₀ (fun y hy => (h.positive y hy).ne')) u

theorem mono : StrictMonoOn (elapsed a v) (Ioi a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ u => (h.rate u).continuousAt.continuousWithinAt)
  intro y u
  rw [(h.rate (interior_subset u)).deriv]
  exact inv_pos.mpr (h.positive _ (interior_subset u))

theorem isOpen : IsOpen (window a v) :=
  JacobiEvolution.Relational.open_range isOpen_Ioi (convex_Ioi _)
    (fun _ u => (h.rate u).continuousAt.continuousWithinAt) h.mono

theorem convex : Convex ℝ (window a v) :=
  ((convex_Ioi _).isPreconnected.image _ (fun _ u =>
    (h.rate u).continuousAt.continuousWithinAt)).convex

theorem cover : radius a v '' window a v = Ioi a :=
  h.mono.injOn.invFunOn_image (Subset.refl _)

theorem inverse : LeftInvOn (radius a v) (elapsed a v) (Ioi a) :=
  h.mono.injOn.leftInvOn_invFunOn

theorem increasing : StrictMonoOn (radius a v) (window a v) := by
  rintro _ ⟨x,p,rfl⟩ _ ⟨y,q,rfl⟩ lt
  rw [h.inverse p,h.inverse q]
  exact (h.mono.lt_iff_lt p q).mp lt

theorem dr (u : t ∈ window a v) : HasDerivAt (radius a v) (v (radius a v t)) t := by
  have g : radius a v t ∈ Ioi a := Function.invFunOn_mem u
  have c := h.increasing.continuousAt_of_image_mem_nhds (h.isOpen.mem_nhds u)
    (by rw [h.cover]; exact isOpen_Ioi.mem_nhds g)
  have b : ∀ᶠ s in 𝓝 t, elapsed a v (radius a v s) = s := by
    filter_upwards [h.isOpen.mem_nhds u] using fun _ z => Function.invFunOn_eq z
  simpa only [inv_inv] using!
    HasDerivAt.of_local_left_inverse c (h.rate g) (inv_ne_zero (h.positive _ g).ne') b

theorem coord (c : ContinuousOn f (Ioi a)) (u : t ∈ window a v) :
    HasDerivAt (integrate a v f) (f (radius a v t)) t := by
  have g : radius a v t ∈ Ioi a := Function.invFunOn_mem u
  have k := c.div h.regular (fun x hx => (h.positive _ hx).ne')
  apply ((primitive_rate k g).comp (h:=radius a v) t (h.dr u)).congr_deriv
  exact div_mul_cancel₀ _ (h.positive _ g).ne'

end PositiveSpeed
end
end Theory.EventGeometry.Spherical.Optics
