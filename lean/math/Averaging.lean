import Mathlib
import math.Irreducible

/-!
# Averaging over a group of symmetries

This file checks the argument behind Step 2 of the page, "Symmetries can be made into
rotations", and its aside "Why rotations?".

The page says two things about the reversible changes of a system. First, coordinates can be
chosen in which every one of them is a rotation, possibly with a mirror flip. Second, the same
choice gives the state space a center that no symmetry moves. Both come from one idea. Take
an average over the whole group of symmetries.

## Setting

* `G` is a compact topological group. It is the group of reversible changes.
* `V` is a real vector space with a dot product. The states live in it.
* `ρ g` is the linear map by which the change `g` acts on `V`.
* `hcont` says that `ρ g v` depends continuously on `g`.

The average is taken with Haar measure. On a compact group this is the way of averaging that
gives every part of the group the same weight wherever it sits.

The page writes the new dot product as the average of `(g u) · (g v)`. This file averages
`(g⁻¹ u) · (g⁻¹ v)` instead. For this form the proof needs only that Haar measure does not
change when the group is shifted from the left.

## Main results

* `exists_invariant_inner`: there is a new dot product on `V` that no symmetry changes.
* `orbit_on_sphere`: in the new dot product every symmetry keeps every length.
* `exists_fixed_state`: a compact convex state space that the symmetries map into itself
  contains a state that no symmetry moves. This state is the center.
* `symmetries_are_rotations`: in suitable coordinates every symmetry keeps the ordinary dot
  product and the ordinary length. Such a map is a rotation, possibly with a mirror flip.
* `symmetries_are_isometries`: the same fact, said with Mathlib's notion of a linear map of
  Euclidean space that keeps all distances.
* `rotations_about_a_center`: the whole step in one statement.
* `states_on_one_sphere`: states that the symmetries can turn into one another are equally far
  from the center.
-/

namespace Theory.Averaging

open MeasureTheory

noncomputable section

variable {G V : Type*}

/-! ## The dot product seen through a symmetry -/

/-- The old dot product of `u` and `v` after both have been moved by the inverse of `g`.
The new dot product is the average of this number over all `g`. -/
def moved [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (u v : V) (g : G) : ℝ :=
  inner ℝ (ρ g⁻¹ u) (ρ g⁻¹ v)

section Algebra

variable [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ρ : G →* (V →L[ℝ] V))

/-- The moved dot product adds up in its first slot. -/
theorem moved_add_left (u₁ u₂ v : V) (g : G) :
    moved ρ (u₁ + u₂) v g = moved ρ u₁ v g + moved ρ u₂ v g := by
  simp only [moved, map_add, inner_add_left]

/-- The moved dot product scales in its first slot. -/
theorem moved_smul_left (c : ℝ) (u v : V) (g : G) :
    moved ρ (c • u) v g = c * moved ρ u v g := by
  simp only [moved, map_smul, real_inner_smul_left]

/-- The moved dot product adds up in its second slot. -/
theorem moved_add_right (u v₁ v₂ : V) (g : G) :
    moved ρ u (v₁ + v₂) g = moved ρ u v₁ g + moved ρ u v₂ g := by
  simp only [moved, map_add, inner_add_right]

/-- The moved dot product scales in its second slot. -/
theorem moved_smul_right (c : ℝ) (u v : V) (g : G) :
    moved ρ u (c • v) g = c * moved ρ u v g := by
  simp only [moved, map_smul, real_inner_smul_right]

/-- The moved dot product does not care about the order of its two vectors. -/
theorem moved_comm (u v : V) (g : G) : moved ρ u v g = moved ρ v u g := by
  unfold moved
  exact real_inner_comm _ _

/-- The moved dot product of a vector with itself is never negative. -/
theorem moved_self_nonneg (v : V) (g : G) : 0 ≤ moved ρ v v g := by
  unfold moved
  exact real_inner_self_nonneg

/-- Moving by the identity changes nothing. So one term of the average is the old dot
product itself. -/
theorem moved_one (u v : V) : moved ρ u v 1 = inner ℝ u v := by
  simp only [moved, inv_one, map_one, one_apply_eq_self]

/-- Applying a symmetry `h` to both vectors only shifts the group element. This is the key
step. An average over the whole group does not notice such a shift. -/
theorem moved_apply_apply (h g : G) (u v : V) :
    moved ρ (ρ h u) (ρ h v) g = moved ρ u v (h⁻¹ * g) := by
  simp only [moved, mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]

/-- A symmetry undoes the symmetry of the inverse group element. -/
theorem symmetry_after_inverse (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  have h : ρ (g * g⁻¹) v = v := by
    simp only [mul_inv_cancel, map_one, one_apply_eq_self]
  simpa only [map_mul, mul_apply_eq_comp] using h

/-- The symmetry of the inverse group element undoes a symmetry. -/
theorem inverse_after_symmetry (g : G) (v : V) : ρ g⁻¹ (ρ g v) = v := by
  have h : ρ (g⁻¹ * g) v = v := by
    simp only [inv_mul_cancel, map_one, one_apply_eq_self]
  simpa only [map_mul, mul_apply_eq_comp] using h

/-- A symmetry as a linear map that can be undone. Its inverse is the symmetry of the inverse
group element. -/
def symmetryEquiv (g : G) : V ≃ₗ[ℝ] V where
  toFun := ρ g
  invFun := ρ g⁻¹
  map_add' u v := (ρ g).map_add u v
  map_smul' c v := (ρ g).map_smulₛₗ c v
  left_inv v := inverse_after_symmetry ρ g v
  right_inv v := symmetry_after_inverse ρ g v

/-- The linear map that can be undone acts exactly as the symmetry does. -/
theorem symmetryEquiv_apply (g : G) (v : V) : symmetryEquiv ρ g v = ρ g v :=
  rfl

end Algebra

/-! ## Continuity and the average -/

/-- The moved dot product depends continuously on the group element. -/
theorem moved_continuous [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ρ : G →* (V →L[ℝ] V))
    (hcont : ∀ v, Continuous fun g => ρ g v) (u v : V) : Continuous (moved ρ u v) := by
  have hu : Continuous fun g : G => ρ g⁻¹ u := (hcont u).comp continuous_inv
  have hv : Continuous fun g : G => ρ g⁻¹ v := (hcont v).comp continuous_inv
  show Continuous fun g : G => inner ℝ (ρ g⁻¹ u) (ρ g⁻¹ v)
  exact hu.inner hv

/-- On a compact group the moved dot product can be averaged. -/
theorem moved_integrable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (ρ : G →* (V →L[ℝ] V))
    (hcont : ∀ v, Continuous fun g => ρ g v) (u v : V) : Integrable (moved ρ u v) μ :=
  (moved_continuous ρ hcont u v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The average over the group of the moved dot product of `u` and `v`.
When `μ` is a Haar measure this is the new dot product. -/
def avg [Group G] [MeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure G) (ρ : G →* (V →L[ℝ] V)) (u v : V) : ℝ :=
  ∫ g, moved ρ u v g ∂μ

/-- The average adds up in its first slot. -/
theorem avg_add_left [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (ρ : G →* (V →L[ℝ] V))
    (hcont : ∀ v, Continuous fun g => ρ g v) (u₁ u₂ v : V) :
    avg μ ρ (u₁ + u₂) v = avg μ ρ u₁ v + avg μ ρ u₂ v := by
  unfold avg
  calc ∫ g, moved ρ (u₁ + u₂) v g ∂μ
      = ∫ g, (moved ρ u₁ v g + moved ρ u₂ v g) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun g => moved_add_left ρ u₁ u₂ v g)
    _ = ∫ g, moved ρ u₁ v g ∂μ + ∫ g, moved ρ u₂ v g ∂μ :=
        integral_add (moved_integrable μ ρ hcont u₁ v) (moved_integrable μ ρ hcont u₂ v)

/-- The average scales in its first slot. -/
theorem avg_smul_left [Group G] [MeasurableSpace G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (μ : Measure G) (ρ : G →* (V →L[ℝ] V)) (c : ℝ) (u v : V) :
    avg μ ρ (c • u) v = c * avg μ ρ u v := by
  unfold avg
  calc ∫ g, moved ρ (c • u) v g ∂μ
      = ∫ g, c * moved ρ u v g ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun g => moved_smul_left ρ c u v g)
    _ = c * ∫ g, moved ρ u v g ∂μ := integral_const_mul c _

/-- The average adds up in its second slot. -/
theorem avg_add_right [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (ρ : G →* (V →L[ℝ] V))
    (hcont : ∀ v, Continuous fun g => ρ g v) (u v₁ v₂ : V) :
    avg μ ρ u (v₁ + v₂) = avg μ ρ u v₁ + avg μ ρ u v₂ := by
  unfold avg
  calc ∫ g, moved ρ u (v₁ + v₂) g ∂μ
      = ∫ g, (moved ρ u v₁ g + moved ρ u v₂ g) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun g => moved_add_right ρ u v₁ v₂ g)
    _ = ∫ g, moved ρ u v₁ g ∂μ + ∫ g, moved ρ u v₂ g ∂μ :=
        integral_add (moved_integrable μ ρ hcont u v₁) (moved_integrable μ ρ hcont u v₂)

/-- The average scales in its second slot. -/
theorem avg_smul_right [Group G] [MeasurableSpace G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (μ : Measure G) (ρ : G →* (V →L[ℝ] V)) (c : ℝ) (u v : V) :
    avg μ ρ u (c • v) = c * avg μ ρ u v := by
  unfold avg
  calc ∫ g, moved ρ u (c • v) g ∂μ
      = ∫ g, c * moved ρ u v g ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun g => moved_smul_right ρ c u v g)
    _ = c * ∫ g, moved ρ u v g ∂μ := integral_const_mul c _

/-- The average does not care about the order of its two vectors. -/
theorem avg_comm [Group G] [MeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure G) (ρ : G →* (V →L[ℝ] V)) (u v : V) : avg μ ρ u v = avg μ ρ v u := by
  unfold avg
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => moved_comm ρ u v g)

/-- No symmetry changes the average. This is where the evenness of Haar measure is used.
Shifting the group element does not change an average over the whole group. -/
theorem avg_invariant [Group G] [MeasurableSpace G] [MeasurableMul G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (μ : Measure G) [Measure.IsMulLeftInvariant μ]
    (ρ : G →* (V →L[ℝ] V)) (h : G) (u v : V) :
    avg μ ρ (ρ h u) (ρ h v) = avg μ ρ u v := by
  unfold avg
  calc ∫ g, moved ρ (ρ h u) (ρ h v) g ∂μ
      = ∫ g, moved ρ u v (h⁻¹ * g) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun g => moved_apply_apply ρ h g u v)
    _ = ∫ g, moved ρ u v g ∂μ := integral_mul_left_eq_self (moved ρ u v) h⁻¹

/-- The average of a nonzero vector with itself is positive. The averaged number is never
negative and depends continuously on the group element. At the identity it is the old
squared length, which is positive. Haar measure gives weight to every open part of the group. -/
theorem avg_pos [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure G) [Measure.IsHaarMeasure μ] (ρ : G →* (V →L[ℝ] V))
    (hcont : ∀ v, Continuous fun g => ρ g v) {v : V} (hv : v ≠ 0) : 0 < avg μ ρ v v := by
  have h1 : moved ρ v v 1 ≠ 0 := by
    rw [moved_one]
    exact inner_self_ne_zero.mpr hv
  unfold avg
  exact (moved_continuous ρ hcont v v).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun g => moved_self_nonneg ρ v g) h1

/-- The averaged dot product, packaged as a map that is linear in each of its two slots. -/
def avgInner [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (ρ : G →* (V →L[ℝ] V))
    (hcont : ∀ v, Continuous fun g => ρ g v) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (avg μ ρ)
    (fun u₁ u₂ v => avg_add_left μ ρ hcont u₁ u₂ v)
    (fun c u v => by simpa only [smul_eq_mul] using avg_smul_left μ ρ c u v)
    (fun u v₁ v₂ => avg_add_right μ ρ hcont u v₁ v₂)
    (fun c u v => by simpa only [smul_eq_mul] using avg_smul_right μ ρ c u v)

/-- The packaged map gives the average. This is the formula in the aside of the page, with
one change. The page moves `u` and `v` by `g`. Here they are moved by the inverse of `g`.
The inverse form is used because it needs only the evenness of Haar measure under shifts from
the left, which Mathlib provides for every compact group. -/
theorem avgInner_apply [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (ρ : G →* (V →L[ℝ] V))
    (hcont : ∀ v, Continuous fun g => ρ g v) (u v : V) :
    avgInner μ ρ hcont u v = avg μ ρ u v :=
  rfl

/-- On a compact group Haar measure can be scaled so that the whole group has weight one.
Then integrating against it is a true average. -/
theorem haarMeasure_top_univ [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G) Set.univ = 1 := by
  have h : Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
      ((⊤ : TopologicalSpace.PositiveCompacts G) : Set G) = 1 := Measure.haarMeasure_self
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h

/-! ## A dot product that no symmetry changes -/

/-- **Symmetries can be made into rotations, first half.** A compact group of linear
symmetries leaves some dot product unchanged. The new dot product `B` is symmetric. It is
positive on every nonzero vector. And moving both vectors by the same symmetry does not
change it. It is found by averaging the old dot product over the group, as the aside
"Why rotations?" says. -/
theorem exists_invariant_inner [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      (∀ u v, B u v = B v u) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
        (∀ g u v, B (ρ g u) (ρ g v) = B u v) := by
  borelize G
  refine ⟨avgInner (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) ρ hcont,
    fun u v => ?_, fun v hv => ?_, fun g u v => ?_⟩
  · simp only [avgInner_apply]
    exact avg_comm _ ρ u v
  · simp only [avgInner_apply]
    exact avg_pos _ ρ hcont hv
  · simp only [avgInner_apply]
    exact avg_invariant _ ρ g u v

/-- **States that symmetries connect lie on one sphere.** If no symmetry changes the dot
product `B`, as in `exists_invariant_inner`, then every symmetry keeps the squared length
`B v v` of every vector. So all the vectors that symmetries turn into one another are at the
same distance from the origin. -/
theorem orbit_on_sphere [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ g u v, B (ρ g u) (ρ g v) = B u v) :
    ∀ g v, B (ρ g v) (ρ g v) = B v v :=
  fun g v => hB g v v

/-- The same fact with a square root. Every symmetry keeps the length `√(B v v)`. A linear
map that keeps all lengths is a rotation, possibly with a mirror flip. -/
theorem symmetries_keep_length [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ g u v, B (ρ g u) (ρ g v) = B u v) :
    ∀ g v, Real.sqrt (B (ρ g v) (ρ g v)) = Real.sqrt (B v v) :=
  fun g v => by rw [hB g v v]

/-- The sphere is centered on any point that no symmetry moves. If `c` is such a point, every
symmetry keeps the distance of every state `s` from `c`. In the words of the page, rotations
keep every point at its distance from the center. -/
theorem orbit_on_sphere_about_center [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ g u v, B (ρ g u) (ρ g v) = B u v) {c : V} (hc : ∀ g, ρ g c = c) (g : G) (s : V) :
    B (ρ g s - c) (ρ g s - c) = B (s - c) (s - c) := by
  have h : ρ g s - c = ρ g (s - c) := by rw [map_sub, hc g]
  rw [h, hB]

/-- **Pure states lie on a sphere.** Let no symmetry change `B` and let no symmetry move `c`.
Suppose the symmetries can turn any state of a set `P` into any other state of `P`. Then all
states of `P` are equally far from `c`. On the page `P` is the set of pure states, and the
assumption is what pure-state reachability says about them. -/
theorem states_on_one_sphere [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ g u v, B (ρ g u) (ρ g v) = B u v) {c : V} (hc : ∀ g, ρ g c = c)
    {P : Set V} (hP : ∀ s ∈ P, ∀ t ∈ P, ∃ g, ρ g s = t) :
    ∀ s ∈ P, ∀ t ∈ P, B (s - c) (s - c) = B (t - c) (t - c) := by
  intro s hs t ht
  obtain ⟨g, rfl⟩ := hP s hs t ht
  exact (orbit_on_sphere_about_center ρ B hB hc g s).symm

/-! ## A center that no symmetry moves -/

/-- The center, for any Haar measure of total weight one. Take any state `s` and average its
images `ρ g s` over the group. The average stays inside a closed convex set. And applying a
symmetry `h` to the average only shifts the group element, so it changes nothing. -/
theorem exists_fixed_state_of_measure [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v)
    {S : Set V} (hne : S.Nonempty) (hclosed : IsClosed S) (hconv : Convex ℝ S)
    (hS : ∀ g, ρ g '' S ⊆ S) :
    ∃ c ∈ S, ∀ g, ρ g c = c := by
  obtain ⟨s, hs⟩ := hne
  have hint : Integrable (fun g => ρ g s) μ :=
    (hcont s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ g, ρ g s ∂μ, hconv.integral_mem hclosed
    (Filter.Eventually.of_forall fun g => hS g (Set.mem_image_of_mem _ hs)) hint, fun h => ?_⟩
  calc ρ h (∫ g, ρ g s ∂μ) = ∫ g, ρ h (ρ g s) ∂μ := ((ρ h).integral_comp_comm hint).symm
    _ = ∫ g, ρ (h * g) s ∂μ := by simp only [map_mul, mul_apply_eq_comp]
    _ = ∫ g, ρ g s ∂μ := integral_mul_left_eq_self (fun g => ρ g s) h

/-- **A center that no symmetry moves.** Let the state space `S` be nonempty, compact and
convex, and let every symmetry map `S` into itself. Then `S` contains a state `c` that every
symmetry leaves where it is. It is the average of `ρ g s` over the group, for any state `s`,
exactly as the page says. -/
theorem exists_fixed_state [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v)
    {S : Set V} (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (hS : ∀ g, ρ g '' S ⊆ S) :
    ∃ c ∈ S, ∀ g, ρ g c = c := by
  borelize G
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : IsProbabilityMeasure
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) :=
    ⟨haarMeasure_top_univ⟩
  exact exists_fixed_state_of_measure
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) ρ hcont hne
    hcomp.isClosed hconv hS

/-- **Step 2 in one statement.** For a compact group of symmetries of a compact convex state
space there are a dot product `B` and a center `c` in the state space such that:
`B` is symmetric and positive, no symmetry moves `c`, no symmetry changes `B`, and every
symmetry keeps the distance of every state from `c`. So each symmetry turns the state space
about its center, and states that symmetries connect lie on one sphere around it. -/
theorem rotations_about_a_center [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v)
    {S : Set V} (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (hS : ∀ g, ρ g '' S ⊆ S) :
    ∃ (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : V), c ∈ S ∧
      (∀ u v, B u v = B v u) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      (∀ g, ρ g c = c) ∧ (∀ g u v, B (ρ g u) (ρ g v) = B u v) ∧
      ∀ g s, B (ρ g s - c) (ρ g s - c) = B (s - c) (s - c) := by
  obtain ⟨B, hsymm, hpos, hinv⟩ := exists_invariant_inner ρ hcont
  obtain ⟨c, hcS, hc⟩ := exists_fixed_state ρ hcont hne hcomp hconv hS
  exact ⟨B, c, hcS, hsymm, hpos, hc, hinv,
    fun g s => orbit_on_sphere_about_center ρ B hinv hc g s⟩

/-! ## Coordinates in which every symmetry is a rotation -/

/-- A map of two vectors that is linear in each slot, symmetric, and positive on nonzero
vectors is a dot product in the sense of Mathlib. -/
@[instance_reducible]
def coreOfForm {E : Type*} [AddCommGroup E] [Module ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsymm : ∀ u v, B u v = B v u) (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    InnerProductSpace.Core ℝ E where
  inner u v := B u v
  conj_inner_symm u v := by
    show (starRingEnd ℝ) (B v u) = B u v
    rw [conj_trivial]
    exact hsymm v u
  re_inner_nonneg v := by
    show 0 ≤ RCLike.re (B v v)
    rw [RCLike.re_to_real]
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hpos v hv).le
  add_left u v w := by
    show B (u + v) w = B u w + B v w
    rw [map_add, LinearMap.add_apply]
  smul_left u v r := by
    show B (r • u) v = (starRingEnd ℝ) r * B u v
    rw [map_smul, LinearMap.smul_apply, conj_trivial, smul_eq_mul]
  definite v h := by
    by_contra hv
    exact (hpos v hv).ne' h

/-- Any such dot product is the ordinary dot product in suitable coordinates. There is a
linear change of coordinates `T` from the space to ordinary Euclidean space that turns `B`
into the ordinary dot product. -/
theorem exists_coordinates {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ u v, B u v = B v u) (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ T : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      ∀ u v, inner ℝ (T u) (T v) = B u v := by
  let : InnerProductSpace.Core ℝ E := coreOfForm B hsymm hpos
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore _
  have key : ∀ u v : E, inner ℝ ((stdOrthonormalBasis ℝ E).repr.toLinearEquiv u)
      ((stdOrthonormalBasis ℝ E).repr.toLinearEquiv v) = B u v := by
    intro u v
    show inner ℝ ((stdOrthonormalBasis ℝ E).repr u) ((stdOrthonormalBasis ℝ E).repr v) = B u v
    rw [LinearIsometryEquiv.inner_map_map]
    rfl
  exact ⟨(stdOrthonormalBasis ℝ E).repr.toLinearEquiv, key⟩

/-- **Symmetries can be made into rotations, second half.** There is a choice of coordinates
`T` on `V` in which every symmetry keeps the ordinary dot product of Euclidean space, and so
keeps the ordinary length. A linear map with this property is a rotation, possibly with a
mirror flip. Here `T (ρ g (T.symm x))` is the symmetry `g` written in the new coordinates. -/
theorem symmetries_are_rotations [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v) :
    ∃ T : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      (∀ (g : G) (x y : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))),
        inner ℝ (T (ρ g (T.symm x))) (T (ρ g (T.symm y))) = inner ℝ x y) ∧
      ∀ (g : G) (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))),
        ‖T (ρ g (T.symm x))‖ = ‖x‖ := by
  obtain ⟨B, hsymm, hpos, hinv⟩ := exists_invariant_inner ρ hcont
  obtain ⟨T, hT⟩ := exists_coordinates B hsymm hpos
  have hdot : ∀ (g : G) (x y : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))),
      inner ℝ (T (ρ g (T.symm x))) (T (ρ g (T.symm y))) = inner ℝ x y := by
    intro g x y
    rw [hT, hinv, ← hT]
    simp only [LinearEquiv.apply_symm_apply]
  refine ⟨T, hdot, fun g x => ?_⟩
  have h : ‖T (ρ g (T.symm x))‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact hdot g x x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- **Symmetries can be made into rotations, in the words of Mathlib.** In the coordinates
`T` every symmetry `g` becomes a map `U` of ordinary Euclidean space that is linear, can be
undone, and keeps all distances. That is what the type `≃ₗᵢ[ℝ]` means. Such a map is a
rotation, possibly with a mirror flip. The equation `T (ρ g v) = U (T v)` says that `U` is the
symmetry `g` written in the new coordinates. -/
theorem symmetries_are_isometries [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v) :
    ∃ T : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      ∀ g : G, ∃ U : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
        ∀ v : V, T (ρ g v) = U (T v) := by
  obtain ⟨T, hdot, -⟩ := symmetries_are_rotations ρ hcont
  refine ⟨T, fun g => ⟨(T.symm.trans ((symmetryEquiv ρ g).trans T)).isometryOfInner
    (fun x y => hdot g x y), fun v => ?_⟩⟩
  show T (ρ g v) = T (ρ g (T.symm (T v)))
  rw [LinearEquiv.symm_apply_apply]

end

end Theory.Averaging
