import math.EventAdS

/-!
# The boundary and metric of the constructed bulk

Near the chosen event its ray has a unique representative on the
Poincaré section. The rescaled interior points converge to the original
column. The same tangent square gives both the boundary metric and the
transverse part of the induced interior metric.
-/

namespace Theory.EventGeometry.Holography.Minimal
noncomputable section
open Cone PoincareAdS Module Set Filter Topology

variable {E : Type*} {D : Table E} {p : E} {n : ℕ} (M : Minimal D p n)
  {L : ℝ} (hL : 0 < L)

def coord := M.locate M.size_eq M.basis

@[simp] theorem base : M.coord p = 0 := M.locate_base _ _

theorem coordinates {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (C : Patch D p V) :
    LocalTest D p M.coord := M.localTest _ _ C

theorem pair {x y : E} (hx : M.scale x ≠ 0) (hy : M.scale y ≠ 0) :
    D x y = M.scale x * M.scale y * eta (M.coord x - M.coord y) := by
  rw [M.flat M.size_eq M.basis x y hx hy,M.normalized_basis]; rfl

theorem on_section {x : E} (hx : M.scale x ≠ 0) :
    M.ambient hL (point D x) = M.scale x • sectionPoint L 0 (M.coord x) := by
  have a := M.extend_image hL (M.ray (M.position M.size_eq x))
  rw [M.normalized M.size_eq hx,map_smul] at a
  have b : M.embedSpace L (M.ray (M.position M.size_eq x)) = sectionPoint L 0 (M.coord x) := by
    obtain ⟨u,v,w⟩ := M.light L (M.ray (M.position M.size_eq x))
    apply light_ext
    · rw [u,plus_section,Frame.ray,mul_one]
    · rw [v,minus_section,Frame.ray,zero_pow (by decide : 2 ≠ 0),zero_add,
        ← M.normalized_basis,coord,Frame.locate,LinearEquiv.apply_symm_apply]
    · rw [w,parallel_section]
      rfl
  rw [← b,← a,smul_inv_smul₀ hx]

theorem boundary_limit {x : E} (hx : M.scale x ≠ 0) :
    Tendsto (fun z => (M.scale x * z/L) • embed L z (M.coord x)) (𝓝[>] 0)
      (𝓝 (M.ambient hL (point D x))) := by
  rw [M.on_section hL hx]
  have c : Continuous (fun z : ℝ => M.scale x • sectionPoint L z (M.coord x)) :=
    (continuous_const (y := M.scale x)).smul
      ((section_continuous (n := n) L).comp (continuous_id.prodMk (continuous_const (y := M.coord x))))
  apply ((c.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have t : 0 < z := hz
  rw [embed,smul_smul,show M.scale x * z/L * (L/z) = M.scale x by field_simp]

theorem at_boundary (x : E) (v : Boundary n) :
    quad (tangent L 0 0 (M.coord x) v) = M.r.square (M.basis v) :=
  (boundary_metric _ _ _).trans (M.normalized_basis v).symm

include hL in
theorem interior {z : ℝ} (hz : 0 < z) (x : E) (w : ℝ) (v : Boundary n) :
    embed L z (M.coord x) ∈ patch n L ∧
    quad (velocity L z w (M.coord x) v) = L^2/z^2 * (w^2 + M.r.square (M.basis v)) := by
  exact ⟨in_patch hL hz _,by rw [induced hL hz,M.normalized_basis]⟩

/- An exact interior prediction in terms of two normalized boundary
readings and the two chosen depths. -/
include hL in
theorem interior_separation {x y : E} (hx : M.scale x ≠ 0) (hy : M.scale y ≠ 0)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    quad (embed L z (M.coord x) - embed L w (M.coord y)) =
    L^2 / (z*w) * ((z-w)^2 + D x y / (M.scale x * M.scale y)) := by
  have a (u v : Ambient n) : plus (u-v) = plus u - plus v := by simp [plus]; ring
  have b (u v : Ambient n) : minus (u-v) = minus u - minus v := by simp [minus]; ring
  have d (u v : Ambient n) : parallel (u-v) = parallel u - parallel v := rfl
  have g (r : ℝ) (v : Ambient n) : minus (r • v) = r*minus v := by simp [minus,mul_sub]
  rw [quad_light,a,b,d,plus_embed,plus_embed,embed,embed,g,g,minus_section,minus_section,
    parallel_smul,parallel_smul,parallel_section,parallel_section,
    sub_eq_add_neg ((L/z) • _),← neg_smul,eta_pair,M.pair hx hy]
  have dist : eta (M.coord x - M.coord y) =
      eta (M.coord x) - dEta (M.coord x) (M.coord y) + eta (M.coord y) := by
    simpa [sub_eq_add_neg] using eta_pair 1 (-1) (M.coord x) (M.coord y)
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hx hy),dist]
  field_simp
  ring

end
end Theory.EventGeometry.Holography.Minimal
