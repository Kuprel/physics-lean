import math.EventRayEdge
import math.EventLogIntegral

/-!
# Winding of a critical ray

Use areal radius as a label on the outgoing solution. Its affine
parameter and its unwrapped azimuth go to minus infinity at the
inner endpoint. Every observer above the photon sphere can receive
a ray with arbitrarily many complete turns in its past.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Filter Topology

structure Critical (G : Exterior) (E L : ℝ) : Prop where
  future : 0 < E
  positive : 0 < L
  edge : L^2 * G.A G.p = E^2

def azimuth (G : Exterior) (E L : ℝ) :=
  primitive (√G.p) (fun r => L/r^2/speed G E L r)

def time (G : Exterior) (E L : ℝ) :=
  primitive (√G.p) (fun r => E/G.F (r^2)/speed G E L r)

theorem sq_limit (G : Exterior) :
    Tendsto (fun r => r^2) (𝓝[>] (√G.p)) (𝓝 G.p) := by
  simpa [sq_sqrt G.p_pos.le] using!
    (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (√G.p))
      (continuousAt_id (x:=√G.p)).tendsto).pow 2

namespace Critical
variable {G : Exterior} {E L r : ℝ} (h : Critical G E L)
include h

theorem clear : Clear G E L (√G.p) := edge_clear h.future h.edge

theorem affine :
    Tendsto (elapsed (√G.p) (speed G E L)) (𝓝[>] (√G.p)) atBot := by
  apply divergent (fun _ u => h.clear.good.rate u) (inv_pos.mpr (exponent_pos h.future h.edge))
  apply ((critical_rate h.edge).inv₀ (exponent_pos h.future h.edge).ne').congr'
  filter_upwards with r
  rw [inv_div,div_eq_mul_inv]

theorem dφ (u : √G.p < r) :
    HasDerivAt (azimuth G E L) (L/r^2/speed G E L r) r := by
  apply primitive_rate _ u
  apply ContinuousOn.div₀ _ h.clear.good.regular (fun _ p => (h.clear.positive p).ne')
  exact continuousOn_const.div (continuousOn_id.pow 2) fun _ p =>
    pow_ne_zero 2 (radial_pos ((peak G).trans p)).ne'

theorem dt (u : √G.p < r) :
    HasDerivAt (time G E L) (E/G.F (r^2)/speed G E L r) r := by
  apply primitive_rate _ u
  apply ContinuousOn.div₀ _ h.clear.good.regular (fun _ p => (h.clear.positive p).ne')
  intro x p
  have z := (peak G).trans p
  exact (continuousAt_const.div (G.radial_derivatives (inside z).le).1.continuousAt
    (lapse_pos z).ne').continuousWithinAt

theorem spin (u : √G.p < r) : 0 < L/r^2/speed G E L r :=
  div_pos (div_pos h.positive (sq_pos_of_pos (radial_pos ((peak G).trans u))))
    (h.clear.positive u)

theorem winds : Tendsto (azimuth G E L) (𝓝[>] (√G.p)) atBot := by
  apply divergent (fun _ u => h.dφ u)
    (div_pos (div_pos h.positive G.p_pos) (exponent_pos h.future h.edge))
  apply ((tendsto_const_nhds.div (sq_limit G) G.p_pos.ne').div
    (critical_rate h.edge) (exponent_pos h.future h.edge).ne').congr'
  filter_upwards with r
  change L/r^2/(speed G E L r/(r-√G.p)) = _
  rw [div_div_eq_mul_div]
  ring

theorem turns (u : √G.p < r) {d : ℝ} (b : 0 < d) :
    ∃ x ∈ Ioo (√G.p) r, azimuth G E L r - azimuth G E L x = d :=
  full_span (fun _ p => (h.dφ p).continuousAt.continuousWithinAt) h.winds u b

theorem path (u : √G.p < r) :
    let s := speed G E L
    let a := √G.p
    let t := elapsed a s r
    let R := radius a s
    let T := integrate a s (fun x => E / G.F (x^2))
    let φ := integrate a s (fun x => L / x^2)
    NullAt G E L T R φ (s ∘ R) t ∧ R t = r ∧ T t = time G E L r ∧ φ t = azimuth G E L r := by
  have z := h.clear.good.inverse u
  exact ⟨(h.clear.solution ⟨r,u,rfl⟩).1,z,by simp only [integrate,time,z],
    by simp only [integrate,azimuth,z]⟩

end Critical
end
end Theory.EventGeometry.Spherical.Optics
