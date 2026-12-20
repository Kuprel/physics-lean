import math.ClockAtlas
import math.CoupledPlane

/-!
# Complete time coverage by overlapping experiments

Every continuous symmetric force can be covered by a connected family
of regular, locally reset experiments. Conversely, if the integrated
clock covers the real line, one obtains a unique global law, including
at focuses and after repeated local readings. Shared event identities
and a common frame are part of the input.
-/

namespace Theory.JacobiEvolution.Coupled.Atlas
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.Operator

variable {m : ℕ} {E I : Type*} {L : Atlas m E I} {o : E}

def Covers (L : Atlas m E I) := ∀ e, ∃ i, e ∈ L.region i

theorem connected_of_open {L : Atlas m ℝ I} (cover : L.Covers)
    (op : ∀ i, IsOpen (L.region i)) (o : ℝ) : L.Connected o := by
  let S : Set ℝ := {x | ∃ t, L.Route o x t}
  have move {i : I} {x y : ℝ} (hx : x ∈ L.region i) (hy : y ∈ L.region i)
      (a : x ∈ S) : y ∈ S := by
    obtain ⟨t,d⟩ := a
    exact ⟨_,d.join (Route.step i ⟨x,hx⟩ ⟨y,hy⟩)⟩
  have so : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨i,m⟩ := cover x
    exact mem_of_superset ((op i).mem_nhds m) fun _ n => move m n hx
  have sc : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨i,m⟩ := cover x
    exact mem_of_superset ((op i).mem_nhds m) fun _ n h => hx (move n m h)
  have all := IsClopen.eq_univ (show IsClopen S from ⟨isOpen_compl_iff.mp sc,so⟩)
    ⟨o,0,Route.stay o⟩
  intro e
  show e ∈ S
  rw [all]
  exact mem_univ e

variable [NeZero m]

theorem full_unique {F G : Tidal m} {T U : E → ℝ} (c : L.Connected o)
    (cover : L.Covers) (z : T o = 0) (w : U o = 0) (all : Function.Surjective T)
    (f : L.Realizes F T) (g : L.Realizes G U) : T = U ∧ F = G := by
  have eq : T = U := (f.agrees.unique c z).trans (g.agrees.unique c w).symm
  subst U
  refine ⟨rfl,?_⟩
  suffices F.K = G.K by cases F; cases G; congr
  funext t
  obtain ⟨e,rfl⟩ := all t
  obtain ⟨i,he⟩ := cover e
  exact (f.force_eq i ⟨e,he⟩).trans (g.force_eq i ⟨e,he⟩).symm

theorem global_iff (c : L.Connected o) (cover : L.Covers) :
    L.Consistent o ∧ Function.Surjective (L.integrate o) ↔
      ∃! p : (E → ℝ) × Tidal m, p.1 o = 0 ∧ Function.Surjective p.1 ∧ L.Realizes p.2 p.1 := by
  constructor
  · rintro ⟨h,all⟩
    obtain ⟨F,f⟩ := h.realized c
    refine ⟨(L.integrate o,F),⟨base h.1,all,f⟩,?_⟩
    rintro ⟨T,G⟩ ⟨w,s,g⟩
    have e := full_unique c cover w (base h.1) s g f
    exact Prod.ext e.1 e.2
  · rintro ⟨⟨T,F⟩,⟨z,s,f⟩,_⟩
    exact ⟨f.consistent c z,(f.agrees.unique c z) ▸ s⟩

/-- An existence witness. Time is used to generate synthetic data here.
Only the reports and their incidence enter the reverse implication. -/
theorem complete_cover (r : Fin m) (F : Tidal m) :
    ∃ L : Atlas m ℝ ℝ, L.Covers ∧ L.Connected 0 ∧ L.Realizes F id ∧
      L.Consistent 0 ∧ L.integrate 0 = id := by
  choose W d using fun b : ℝ => some_branch r (shift F b)
  let V := fun b : ℝ => {t : ℝ | t-b ∈ W b}
  let L : Atlas m ℝ ℝ := ⟨V,fun _ => r,fun b e => sample (shift F b) (e.val - b)⟩
  have image (b : ℝ) : range (fun e : W b => e.val) = W b := by ext; simp
  have cov : L.Covers := by
    intro t
    refine ⟨t,?_⟩
    change t - t ∈ W t
    rw [sub_self,← image]
    exact (d t).launch
  have op (b : ℝ) : IsOpen (L.region b) := by
    have ow : IsOpen (W b) := (image b) ▸ (d b).domain
    exact ow.preimage (continuous_id.sub continuous_const)
  have con := connected_of_open cov op 0
  have real : L.Realizes F id := by
    intro b
    refine ⟨b,?_⟩
    have eq : range (fun e : L.region b => id e.val - b) = range (fun e : W b => e.val) := by
      rw [image]
      ext t
      constructor
      · rintro ⟨e,rfl⟩
        exact e.property
      · intro ht
        have h : t+b ∈ V b := by change t+b-b ∈ W b; simpa
        exact ⟨⟨t+b,h⟩,add_sub_cancel_right t b⟩
    constructor
    · rw [eq]; exact (d b).domain
    · rw [eq]; exact (d b).interval
    · rw [eq]; exact (d b).launch
    · rw [eq]; exact (d b).chart
    · intro; rfl
  exact ⟨L,cov,con,real,real.consistent con rfl,(real.agrees.unique con rfl).symm⟩

end
end Theory.JacobiEvolution.Coupled.Atlas

namespace Theory.EinsteinGeometry.Wave.Coupled
noncomputable section
open JacobiEvolution JacobiEvolution.Coupled
open scoped Matrix.Norms.Operator ContDiff

/-- Agreement on a complete atlas constrains the entire metric field
and every two-event transition, including events in different charts. -/
theorem global_prediction {E I : Type*} {L : Atlas 2 E I} {o : E}
    {F G : Tidal 2} {T U : E → ℝ} (c : L.Connected o) (cover : L.Covers)
    (z : T o = 0) (w : U o = 0) (all : Function.Surjective T)
    (f : L.Realizes F T) (g : L.Realizes G U)
    (sm : ContDiff ℝ ∞ F.K) (sn : ContDiff ℝ ∞ G.K) :
    T = U ∧ (Plane.wave sm).patch.g = (Plane.wave sn).patch.g ∧
      predictions F T = predictions G U := by
  obtain ⟨rfl,rfl⟩ := Atlas.full_unique c cover z w all f g
  exact ⟨rfl,rfl,rfl⟩

end
end Theory.EinsteinGeometry.Wave.Coupled
