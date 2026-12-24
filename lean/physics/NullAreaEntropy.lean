import math.NullAreaEntropy
import physics.NullVacuumCheck

/-!
# Focusing at a stationary cut

On the scalar null plane move a disk of the cut. Compare the vacuum-subtracted entropy beyond the cut
with a two-dimensional screen transported by geodesic deviation. Use the same affine parameter and
normalize both contributions by their initial areas. The comparison keeps
the tidal trace and the scalar stress separate until the last step.

The scalar calculation is in Minkowski space. Relating the screen curvature
to that stress is an explicit additional hypothesis on the comparison.
-/

namespace Theory.NullStress
noncomputable section
open Filter Topology CutEntropy LightFront ScalarPlane Raychaudhuri
open scoped Real

variable {J J' K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {C : Cut} {x : State C.space} {z : ℂ} {ℏ m G : ℝ}

/-- A single bounded preparation commuting with the right Weyl operators
of a uniformly earlier cut gives finite earlier entropy on every patch. -/
theorem earlier_of_prepared {l : ℝ} (hl : l < 0) (B : Space C →L[ℂ] Space C)
    (comm : ∀ u ∈ (shifted C l).space, C.W u * B = B * C.W u)
    (prep : x.val = B (C.coherent 0)) (R : Region) (m : ℝ) :
    (R.split C m).Earlier x := by
  let q := R.split C m
  have mem : B ∈ q.left l :=
    (R.geometric C m l B).mpr fun u hu => comm u (later R C hl.le le_rfl hu)
  have vac : q.Ω = C.coherent 0 := Subtype.ext q.vacuum_eq
  refine ⟨l, hl, (q.logarithm x l).1.mp ?_⟩
  exact RelativeGraph.FiniteAt.prepared (NullPatch.norm_vacuum (vacuum m) (vacuum m) q.product)
    (NullPatch.cyclic (vacuum m) (vacuum m) q.product l) x ⟨B, mem⟩
    (prep.trans (congrArg B vac.symm))

/-- On the smooth linear domain, the same preparation suffices at every
transverse point. No separate entropy or integrability assumptions remain. -/
theorem LinearDomain.local_of_prepared (hp : 0 < ℏ) (a : x.val ∈ domain C)
    {l : ℝ} (hl : l < 0) (B : Space C →L[ℂ] Space C)
    (comm : ∀ u ∈ (shifted C l).space, C.W u * B = B * C.W u)
    (prep : x.val = B (C.coherent 0)) (m : ℝ) (z : ℂ) :
    Local x ℏ m z :=
  (local_iff hp a).mpr (.of_forall fun A =>
    earlier_of_prepared hl B comm prep (Disk.region z A) m)

/-- A local comparison without any assumption about the sign of the
energy or the existence of a second derivative of entropy. -/
theorem area_entropy_upper (r : RegularState x ℏ m) (h : Local x ℏ m z)
    (dev : ∀ᶠ t in 𝓝 (0 : ℝ), Deviation J J' K t)
    (det : (J 0).det ≠ 0) (par : deformation J J' 0 = 0) (G : ℝ) :
    limsup (fun A => limsup (fun t =>
      (curvature (areaEntropy J G ℏ (entropy x ℏ m z) A) t : EReal))
        (𝓝[>] (0 : ℝ))) (𝓝[>] (0 : ℝ)) ≤
      ((-(K 0).trace / (4 * G * ℏ) + 2 * π * stress x.val ℏ 0 z / ℏ : ℝ) : EReal) := by
  by_contra! e
  obtain ⟨c, hc, bad⟩ := EReal.exists_between_coe_real e
  replace hc := EReal.coe_lt_coe_iff.mp hc
  obtain ⟨b, hb, bc⟩ := exists_between (lt_sub_iff_add_lt'.mpr hc)
  have a := (stationary_area dev det par).div_const (4 * G * ℏ)
  have gap : -(K 0).trace / (4 * G * ℏ) < c - b := by linarith only [bc]
  apply bad.not_ge
  refine limsup_le_of_le (h := ?_)
  filter_upwards [upper r h hb] with A field
  refine limsup_le_of_le (h := ?_)
  filter_upwards [field, a.eventually (gt_mem_nhds gap)] with t ht ha
  apply EReal.coe_le_coe_iff.mpr
  calc
    _ = curvature (fun s => (J s).det / (J 0).det) t / (4 * G * ℏ) +
        curvature (entropy x ℏ m z A) t / A := by
      unfold curvature areaEntropy
      ring
    _ ≤ c := by linarith only [ht, ha]

/-- Local focusing when the null curvature is at least the value given
by the null Einstein equation. -/
theorem focusing (r : RegularState x ℏ m) (h : Local x ℏ m z)
    (dev : ∀ᶠ t in 𝓝 (0 : ℝ), Deviation J J' K t)
    (det : (J 0).det ≠ 0) (par : deformation J J' 0 = 0)
    (g : 0 < G) (source : 8 * π * G * stress x.val ℏ 0 z ≤ (K 0).trace) :
    limsup (fun A => limsup (fun t =>
      (curvature (areaEntropy J G ℏ (entropy x ℏ m z) A) t : EReal))
        (𝓝[>] (0 : ℝ))) (𝓝[>] (0 : ℝ)) ≤ 0 := by
  refine (area_entropy_upper r h dev det par G).trans ?_
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff, neg_div, neg_add_le_iff_le_add, add_zero]
  have hp := r.positive
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith only [source]

/-- A flat parallel bundle and the vacuum attain equality for every
displacement and area, before either limit is taken. -/
theorem flat_vacuum (C : Cut) (G ℏ m : ℝ) (z : ℂ) (A t : ℝ) :
    curvature (areaEntropy (modelJ 0) G ℏ (entropy (ground C) ℏ m z) A) t = 0 := by
  simp [curvature, areaEntropy, modelJ, ground_entropy, two_mul]

end
end Theory.NullStress
