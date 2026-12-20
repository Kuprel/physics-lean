import math.EventSingleOrbit

/-!
# A criterion for arbitrary collections of clock tables

Assume at least one dominant-energy fit. The horizon area is
identifiable precisely when two distinct slopes have equal inferred
areas. An empty list, multiple readings of the same orbit, and all
positive-density surveys fall on the other side. Their possible areas
contain an open interval even with all clock histories fixed.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital Set

variable {E : Type*} {P : E → Snapshot} {G : Exterior}

/-- A condition solely on the decoded tables. -/
def Agreement (P : E → Snapshot) :=
  ∃ i j, slope (P j) < slope (P i) ∧ estimate (P i) = estimate (P j)

namespace Fits
variable (f : Fits P G)

theorem positive_fit (n : G.Dominant) (h : ¬Agreement P) :
    ∃ (H : Exterior) (g : Fits P H), H.Dominant ∧ 0 < H.D H.h ∧ f.SameClocks g := by
  by_cases a : ∃ i j, slope (P j) < slope (P i)
  · obtain ⟨i,j,v⟩ := a
    have k : estimate (P i) ≠ estimate (P j) := fun w => h ⟨i,j,v,w⟩
    exact ⟨G,f,n,f.positive_if_unequal n k G.h le_rfl,fun _ _ => rfl⟩
  · apply f.single n
    intro i j
    exact le_antisymm (not_lt.mp fun w => a ⟨i,j,w⟩) (not_lt.mp fun w => a ⟨j,i,w⟩)

/-- A set of areas, holding fixed the entire family of clock experiments. -/
def possible :=
  {v : ℝ | ∃ (H : Exterior) (g : Fits P H), H.Dominant ∧ f.SameClocks g ∧ H.area = v}

theorem interval (n : G.Dominant) (h : ¬Agreement P) :
    ∃ l u : ℝ, l < u ∧ Ioo l u ⊆ f.possible := by
  obtain ⟨H,g,d,k,w⟩ := f.positive_fit n h
  obtain ⟨l,u,b,r⟩ := H.hidden_interval d k zero_lt_one
  have p : 0 < 4*π := by positivity
  refine ⟨4*π*l,4*π*u,mul_lt_mul_of_pos_left b p,?_⟩
  intro v h₁
  have t : v/(4*π) ∈ Ioo l u :=
    ⟨(lt_div_iff₀ p).mpr (by rw [mul_comm]; exact h₁.1),
      (div_lt_iff₀ p).mpr (by rw [mul_comm]; exact h₁.2)⟩
  obtain ⟨M,y,a,e,_⟩ := (r _ t).2
  refine ⟨M,e.copy g,a,?_,by rw [Exterior.area,y,mul_div_cancel₀ _ p.ne']⟩
  intro i Q
  rw [w i Q]
  simp only [Shared.copy]
  rw [e.site (g.outer i)]

include f in
theorem criterion (n : G.Dominant) : Identifies P ↔ Agreement P := by
  constructor
  · intro a
    by_contra h
    obtain ⟨H,g,d,k,_⟩ := f.positive_fit n h
    obtain ⟨M,b,s,v,_⟩ := H.different_area d k
    exact v (a M H b d (s.copy g) g)
  · rintro ⟨_,_,b,e⟩
    exact (f.area_iff n b).mpr e

theorem decision (n : G.Dominant) :
    (Agreement P ∧ Identifies P ∧ f.possible = {G.area} ∧
      ∀ x ≥ G.h, G.F x = 1-√(G.h/x)) ∨
    (¬Agreement P ∧ ¬Identifies P ∧ ∃ l u : ℝ, l < u ∧ Ioo l u ⊆ f.possible) := by
  by_cases h : Agreement P
  · have k := (f.criterion n).mpr h
    obtain ⟨_,_,b,e⟩ := h
    refine Or.inl ⟨⟨_,_,b,e⟩,k,?_,fun _ v => ((f.entire_exterior n b e).2.2 _ v).2.2.1⟩
    ext v
    constructor
    · rintro ⟨H,g,d,_,rfl⟩
      exact k H G d n g f
    · intro u
      exact ⟨G,f,n,fun _ _ => rfl,(mem_singleton_iff.mp u).symm⟩
  · exact Or.inr ⟨h,mt (f.criterion n).mp h,f.interval n h⟩

end Fits
end
end Theory.EventGeometry.Spherical
