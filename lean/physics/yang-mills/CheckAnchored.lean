import CheckStage
import math.WilsonOmissions

/-!
# Connected Wilson covers anchored at the insertion

The native cover cost is monotone and subadditive for overlapping
sets. Thus the geometric constraint used in the two-copy expansion
also survives restoration of unflagged sites.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonCovers
namespace Blocking
open YM YM.Lattice YM.Wilson YM.RG YM.Source YM.Labels
open scoped Classical

variable {G : Gauge} {c : Side} {X : Support c} {U V : Config G c}

variable {d : ℕ} {F : Frame G d} {o : Site c} {P : Coefficient F c}
  {A : Hol G} {R : Rep G c} {κ B : ℝ} {n : ℕ}
open Real

open WilsonPacking
variable {w : ℝ} {H : Activities G c} {p : BudgetPoint}

open Finset
variable {Y T Z : Support c} {M k : ℕ}

theorem cover_le (m : covers M X Y) : coverNumber M X ≤ Y.card :=
  Nat.find_min' (covers_some M X) ⟨Y,m,rfl⟩

theorem cover_mono (M : ℕ) (h : X ⊆ Y) : coverNumber M X ≤ coverNumber M Y := by
  obtain ⟨W,u,z⟩ := coverNumber_realized M Y
  rw [← z]
  exact cover_le (Y := W) ⟨h.trans u.1,u.2⟩

def linked (X : Support c) := Relation.ReflTransGen
    (fun u v : Site c => u ∈ X ∧ v ∈ X ∧ separation u v ≤ 1)

theorem linked_mono (h : X ⊆ Y) : linked X ≤ linked Y :=
  Relation.ReflTransGen.mono fun _ _ a => ⟨h a.1,h a.2.1,a.2.2⟩

theorem halo_join (M : ℕ) (X Y : Support c) : halo M (X ∪ Y) = halo M X ∪ halo M Y := by
  ext u
  rw [Finset.mem_union,halo_spec,halo_spec,halo_spec]
  constructor
  · rintro ⟨x,h,y⟩
    exact (Finset.mem_union.mp h).imp (fun u => ⟨x,u,y⟩) (fun u => ⟨x,u,y⟩)
  rintro (⟨x,h,y⟩ | ⟨x,h,y⟩)
  · exact ⟨x,mem_union_left _ h,y⟩
  exact ⟨x,mem_union_right _ h,y⟩

theorem cover_glue (h : covers M X T) (g : covers M Y Z) (x : Site c) (a : x ∈ X) (b : x ∈ Y) :
    covers M (X ∪ Y) (T ∪ Z) := by
  change X ∪ Y ⊆ halo M (T ∪ Z) ∧
    ∀ u ∈ halo M (T ∪ Z), ∀ v ∈ halo M (T ∪ Z), linked (halo M (T ∪ Z)) u v
  rw [halo_join]
  refine ⟨union_subset_union h.1 g.1,?_⟩
  intro u j v l
  have f : linked (halo M T ∪ halo M Z) u x := by
    rcases mem_union.mp j with y|y
    · exact linked_mono subset_union_left _ _ (h.2 u y x (h.1 a))
    exact linked_mono subset_union_right _ _ (g.2 u y x (g.1 b))
  apply Relation.ReflTransGen.trans f
  rcases mem_union.mp l with y|y
  · exact linked_mono subset_union_left _ _ (h.2 x (h.1 a) v y)
  exact linked_mono subset_union_right _ _ (g.2 x (g.1 b) v y)

theorem cover_join (M : ℕ) {x : Site c} (a : x ∈ X) (b : x ∈ Y) :
    coverNumber M (X ∪ Y) ≤ coverNumber M X + coverNumber M Y := by
  obtain ⟨T,h,e⟩ := coverNumber_realized M X
  obtain ⟨Z,g,f⟩ := coverNumber_realized M Y
  rw [← e,← f]
  exact (cover_le (cover_glue h g x a b)).trans (card_union_le ..)

def anchored (o : Site c) (M n : ℕ) (X : Support c) (k : ℕ) :=
  n ≤ k ∧ coverNumber M (insert o X) ≤ k

theorem anchor_rule (o : Site c) (n : ℕ) (H : Activities G c) (p : BudgetPoint) :
    Allow (footprint H) (work H p) (anchored o p.B n) := by
  constructor
  · exact fun h y => ⟨y.1,(cover_mono _ (Finset.insert_subset_insert o h)).trans y.2⟩
  intro X k i x q y z
  refine ⟨q.1.trans (Nat.le_add_right ..),?_⟩
  rw [← Finset.insert_union]
  exact (cover_join p.B (mem_insert_of_mem y) z).trans (Nat.add_le_add_right q.2 _)

theorem growth_cover (s : P.Format o A R) (u : growth P R U V Y T k) :
    coverNumber R.p.B (insert o (Y ∪ T)) ≤ k := by
  unfold growth at u
  induction u with
  | start h =>
    rw [Finset.union_empty,Finset.insert_eq_of_mem (forces_origin s h)]
    exact le_rfl
  | switch _ ih => rw [Finset.union_comm]; exact ih
  | skip _ hx _ ih =>
    rw [Finset.union_insert,Finset.insert_eq_of_mem (mem_union_left _ hx)]
    exact ih
  | @add Y T k x i _ hx _ y _ ih =>
    rw [← Finset.union_assoc,← Finset.insert_union]
    exact (cover_join R.p.B (mem_insert_of_mem (mem_union_left T hx)) y).trans
      (Nat.add_le_add_right ih _)

theorem anchor_volume (h : anchored o M n Y k) : Y.card ≤ k * (2*M+1)^4 :=
  (Finset.card_le_card (Finset.subset_insert o Y)).trans ((cover_volume M _).trans
    (Nat.mul_le_mul_right _ h.2))

theorem anchor_reach (h : anchored o M n Y k) : (Y : Set (Site c)) ⊆ around o M k := by
  intro x u
  exact (Nat.le_succ _).trans ((cover_span M (mem_insert_self o Y) (mem_insert_of_mem u)).trans
    (Nat.mul_le_mul_right _ h.2))

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.cover_mono
#print axioms WilsonPublicCheck.Blocking.cover_join
#print axioms WilsonPublicCheck.Blocking.anchor_rule
#print axioms WilsonPublicCheck.Blocking.growth_cover
#print axioms WilsonPublicCheck.Blocking.anchor_volume
#print axioms WilsonPublicCheck.Blocking.anchor_reach
