import checks.CheckWallFrontier
import checks.CheckSlabReflection
import math.WallContrast

/-!
# Two neighboring wall slabs give an odd detector

The input is any detector on the original slab and the change in its
overlap when translated by the slab width. There is no parity restriction.
One of two reflections suffices, at most doubling the width. The plane
coordinates allow either wall and all tangential directions.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial WallContrast
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

variable {g : GaugeGroup} {l : ℕ+} {T L : ℕ} (σ : Equiv.Perm Axis) (y : Site l)

def patch (L T : ℕ) :=
  (front l (2*L) ∪ walls l (2*L)) ∩ (coordinates σ y ⁻¹' walls l T)

theorem patch_mem {a : C(Configuration g l,ℂ)} :
    Reads (patch σ y L T) a ↔ InSlab (2*L) a ∧ OnWalls T (a.comp (frame σ g y)) := by
  constructor
  · intro u
    exact ⟨u.mono inter_subset_left,(reads_frame σ y _ _).mpr (u.mono inter_subset_right)⟩
  rintro ⟨u,v⟩
  exact Reads.inter u ((reads_frame σ y _ _).mp v)

theorem middle_walls (e : σ.symm timeAxis ≠ timeAxis) (L : ℕ)
    {a : C(Configuration g l,ℂ)} (h : Reads (coordinates σ y ⁻¹' walls l T) a) :
    Reads (coordinates σ y ⁻¹' walls l T) (a.comp (middle L g l)) := by
  rw [reads_middle]
  refine h.mono ?_
  rintro ⟨x,i⟩ hx
  have q (z : Site l) : (coordinates σ y (z,i)).2 = σ i := rfl
  have t : height (coordinates σ y (origin i x + jump l (2*L),i)).1 =
      height (coordinates σ y (x,i)).1 := by
    change ((origin i x + jump l (2*L)) (σ.symm timeAxis) + y timeAxis).val =
      (x (σ.symm timeAxis) + y timeAxis).val
    rw [SlabReflection.keeps e]
  change coordinates σ y (origin i x + jump l (2*L),i) ∈ walls l T
  change coordinates σ y (x,i) ∈ walls l T at hx
  simpa only [walls,mem_ofPred_eq,q,t] using hx

theorem middle_patch (e : σ.symm timeAxis ≠ timeAxis) (k : 2*L < l.val)
    {a : C(Configuration g l,ℂ)} (h : Reads (patch σ y L T) a) :
    Reads (patch σ y L T) (a.comp (middle L g l)) := by
  exact Reads.inter (SlabReflection.reflects k (h.mono inter_subset_left))
    (middle_walls σ y e L (h.mono inter_subset_right))

theorem enlarge {a : C(Configuration g l,ℂ)} (h : Reads (patch σ y L T) a)
    {K : ℕ} (u : L ≤ K) : Reads (patch σ y K T) a :=
  Reads.inter (SlabReflection.extend (Nat.mul_le_mul_left 2 u) (h.mono inter_subset_left))
    (h.mono inter_subset_right)

theorem common_patch (e : σ.symm timeAxis ≠ timeAxis) (k : 2*L < l.val) :
    commonLinks L (patch σ y L T) = patch σ y L T := by
  refine inter_eq_left.mpr ?_
  rintro ⟨x,i⟩ hx
  have m := hx.1
  have j : (origin i x + jump l (2*L),i) ∈ front l (2*L) ∪ walls l (2*L) := by
    by_cases b : i = timeAxis
    · subst i
      have r := (temporal_closed _ _).mp m
      rw [temporal_closed,SlabReflection.normal x r k]
      omega
    have r := (spatial_closed _ _ b).mp m
    rw [spatial_closed _ _ b,SlabReflection.spatial _ b r k]
    omega
  refine ⟨j,?_⟩
  have a := hx.2
  change coordinates σ y (x,i) ∈ walls l T at a
  change coordinates σ y (origin i x + jump l (2*L),i) ∈ walls l T
  have t : height (coordinates σ y (origin i x + jump l (2*L),i)).1 =
      height (coordinates σ y (x,i)).1 := by
    change ((origin i x + jump l (2*L)) (σ.symm timeAxis) + y timeAxis).val =
      (x (σ.symm timeAxis) + y timeAxis).val
    rw [SlabReflection.keeps e]
  have q (z : Site l) : (coordinates σ y (z,i)).2 = σ i := rfl
  simpa only [walls,mem_ofPred_eq,q,t] using a

variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

theorem middle_law (l : ℕ+) (L : ℕ) :
    MeasurePreserving (middle L g l) (wilsonLaw g l β ν) (wilsonLaw g l β ν) :=
  (reversal_law ν l β).comp (shift_law ν (jump l (2*L)) β)

theorem middle_sum (L d : ℕ) (U : Configuration g l) :
    middle L g l (middle (L+d) g l U) = advance g l (2*d) U := by
  change timeMirrorLinks (advance g l (2*L) (timeMirrorLinks (advance g l (2*(L+d)) U))) = _
  rw [Nat.mul_add,← advance_add,advance_mirror,twice_links]

def changeScore (L : ℕ) (f a : C(Configuration g l,ℂ)) :=
  contrast (wilsonLaw g l β ν) (advance g l (2*L)) (f.comp (restore σ y g)) a

theorem reflect_change (e : σ.symm timeAxis ≠ timeAxis) (d : ℕ)
    (k : 2*(L+d) < l.val) (f a : C(Configuration g l,ℂ)) (h : Reads (patch σ y L T) a)
    {c : ℝ} (u : c ≤ contrast (wilsonLaw g l β ν) (advance g l (2*d))
      (f.comp (restore σ y g)) a) :
    c/16 ≤ oddScore ν β L σ y T f ∨ c/16 ≤ oddScore ν β (L+d) σ y T f := by
  let b := a.comp (middle L g l)
  have r := middle_patch σ y e (by omega) h
  have z (K : ℕ) (p : L ≤ K) (q : 2*K < l.val) (v : ℝ) :
      score (wilsonLaw g l β ν) (difference (middle K g l) (f.comp (restore σ y g)))
        (v • b) ≤ oddScore ν β K σ y T f := by
    change _ ≤ retained ν β (commonLinks K (patch σ y K T)) (oddPart K (f.comp (restore σ y g)))
    rw [common_patch σ y e q]
    refine (retained_best _ _ _ _).2 ⟨v • b,?_,rfl⟩
    exact fun U V d => congrArg (v • ·) (enlarge σ y r p U V d)
  exact (either_side (middle_law ν β l L) (middle_law ν β l (L+d))
    (middle_twice L) (middle_twice (L+d)) (middle_sum L d) _ _ u).imp
    (fun b => b.trans (z L le_rfl (by omega) _))
    (fun b => b.trans (z (L+d) (Nat.le_add_right _ _) k _))

theorem reflect_choice (e : σ.symm timeAxis ≠ timeAxis) (k : 4*L < l.val)
    (f a : C(Configuration g l,ℂ)) (h : Reads (patch σ y L T) a)
    {c : ℝ} (u : c ≤ changeScore σ y ν β L f a) :
    c/16 ≤ oddScore ν β L σ y T f ∨ c/16 ≤ oddScore ν β (2*L) σ y T f := by
  have m := reflect_change σ y ν β e L (by omega : 2*(L+L) < l.val) f a h u
  rw [← two_mul L] at m
  exact m

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.patch
#print axioms WilsonPublicCheck.SideMirror.patch_mem
#print axioms WilsonPublicCheck.SideMirror.middle_walls
#print axioms WilsonPublicCheck.SideMirror.middle_patch
#print axioms WilsonPublicCheck.SideMirror.enlarge
#print axioms WilsonPublicCheck.SideMirror.common_patch
#print axioms WilsonPublicCheck.SideMirror.middle_law
#print axioms WilsonPublicCheck.SideMirror.middle_sum
#print axioms WilsonPublicCheck.SideMirror.changeScore
#print axioms WilsonPublicCheck.SideMirror.reflect_change
#print axioms WilsonPublicCheck.SideMirror.reflect_choice
