import math.EventNearby

/-!
# A smooth manifold constructed from the table

A region is an open set on which the same function passes the local
test and is injective. The induced topology is the only topology used.
All such regions are included in the atlas, so the preferred chart
chosen at each point has no effect on the set of admissible charts.
-/

namespace Theory.EventGeometry
noncomputable section
open Filter Topology Set
open scoped ContDiff Manifold

variable {E : Type*} {D : Table E} {p : E}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

structure Region (D : Table E) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  source : Set E
  nonempty : source.Nonempty
  isOpen : @IsOpen E (topology D) source
  f : E → V
  inj : InjOn f source
  test : ∀ p ∈ source, LocalTest D p f

namespace Region
variable (U : Region D V)

def back : V → E :=
  let _ : Nonempty E := ⟨U.nonempty.choose⟩
  Function.invFunOn U.f U.source

theorem left {x : E} (h : x ∈ U.source) : U.back (U.f x) = x := by
  let _ : Nonempty E := ⟨U.nonempty.choose⟩
  exact U.inj.leftInvOn_invFunOn h

theorem right {x : V} (h : x ∈ U.f '' U.source) : U.back x ∈ U.source ∧ U.f (U.back x) = x := by
  obtain ⟨p,a,rfl⟩ := h
  rw [U.left a]
  exact ⟨a,rfl⟩

theorem target_open : IsOpen (U.f '' U.source) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,h,rfl⟩
  rw [← (U.test x h).fills]
  let _ := topology D
  exact image_mem_map (U.isOpen.mem_nhds h)

def patch (h : p ∈ U.source) : Patch D p V := by
  let _ := topology D
  have l : U.back ∘ U.f =ᶠ[near D p] id := by
    filter_upwards [U.isOpen.mem_nhds h] with x hx using U.left hx
  have r : U.f ∘ U.back =ᶠ[𝓝 (U.f p)] id := by
    filter_upwards [U.target_open.mem_nhds (mem_image_of_mem _ h)] with y hy using (U.right hy).2
  have t : Tendsto U.back (𝓝 (U.f p)) (near D p) := by
    rw [← (U.test p h).fills,Tendsto,map_map,map_congr l,map_id]
  refine ⟨U.f,U.back,(U.test p h).smooth,(U.test p h).fills.le,?_,l,r⟩
  intro a
  obtain ⟨g,s,e⟩ := (U.test p h).graphs a
  exact s.congr_of_eventuallyEq ((e.comp_tendsto t).trans (r.fun_comp g))

def chart : @OpenPartialHomeomorph E V (topology D) _ := by
  let _ := topology D
  refine ⟨⟨⟨U.f,U.back,U.source,U.f '' U.source,fun _ h => mem_image_of_mem _ h,
    fun _ h => (U.right h).1,fun _ h => U.left h,fun _ h => (U.right h).2⟩,?_,?_⟩,
    U.isOpen,U.target_open⟩
  · intro p hp
    exact (show ContinuousAt U.f p from (U.patch hp).continuous).continuousWithinAt
  · rintro _ ⟨p,hp,rfl⟩
    have c : ContinuousAt U.back (U.f p) := by
      rw [ContinuousAt,U.left hp]
      exact (U.patch hp).tendsto
    exact c.continuousWithinAt

theorem change (W : Region D V) {x : V}
    (h : x ∈ U.f '' U.source) (k : U.back x ∈ W.source) :
    ContDiffAt ℝ ∞ (W.f ∘ U.back) x := by
  have t := (U.patch (U.right h).1).change (W.patch k)
  change ContDiffAt ℝ ∞ (W.f ∘ U.back) (U.f (U.back x)) at t
  rw [(U.right h).2] at t
  exact t

theorem of_local {f : E → V} (h : ∀ᶠ x in near D p, LocalTest D x f) :
    ∃ U : Region D V, p ∈ U.source ∧ U.f = f := by
  let _ := topology D
  have hp : ∀ᶠ x in 𝓝 p, LocalTest D x f := h
  obtain ⟨s,m,inj⟩ := hp.self_of_nhds.separates
  obtain ⟨u,e,op,pu⟩ := mem_nhds_iff.mp (inter_mem m hp)
  exact ⟨⟨u,⟨p,pu⟩,op,f,inj.mono (fun _ a => (e a).1),fun _ a => (e a).2⟩,pu,rfl⟩

end Region

def Covered (D : Table E) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ∀ p, ∃ U : Region D V, p ∈ U.source

/-- Only finite tuples of events are searched for. The same tuple must
work in some neighborhood of the point under consideration. -/
def AtlasTest (D : Table E) (n : ℕ) :=
  ∀ p, ∃ f : Fin n → E, ∀ᶠ q in near D p, LocalTest D q (read D f)

theorem AtlasTest.covered (a : AtlasTest D n) : Covered D (Readings n) := by
  intro p
  obtain ⟨_,b⟩ := a p
  obtain ⟨U,m,_⟩ := Region.of_local b
  exact ⟨U,m⟩

namespace Covered
variable (a : Covered D V)

include a in
@[instance_reducible] def charted : @ChartedSpace V _ E (topology D) := by
  let _ := topology D
  exact ⟨range (Region.chart (D := D) (V := V)),fun p => (a p).choose.chart,
    fun p => (a p).choose_spec,fun _ => mem_range_self _⟩

include a in
theorem hausdorff : @T2Space E (topology D) := by
  apply (hausdorff_iff D).mpr
  intro x y e
  obtain ⟨U,h⟩ := a x
  exact (U.patch h).separates e

theorem manifold :
    let _ := topology D
    let _ := a.charted
    IsManifold 𝓘(ℝ,V) ∞ E := by
  let _ := topology D
  let _ := a.charted
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨U,rfl⟩ ⟨W,rfl⟩ x h
  exact (U.change W h.1.1 h.1.2).contDiffWithinAt

include a in
theorem dimension_eq (p : E) : dimension D p = Module.finrank ℝ V := by
  obtain ⟨U,m⟩ := a p
  exact (U.patch m).rank

end Covered
end
end Theory.EventGeometry
