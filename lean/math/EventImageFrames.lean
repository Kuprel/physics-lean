import math.EventImageGates
import math.EventFortyEightErrors

/-!
# Persistence of the full 48-entry record

Keep the original orbit and flash assignments. The alternative
geometry supplies valid complete histories. Their selected entries
agree exactly. Unmeasured later entries are allowed to differ.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Orbital Optics AxisSurvey AxisSurvey.Span

variable {G : Exterior} {U V : Factor G} {F A B C : Flash G} {j : ℕ}

theorem remember {p : Pairs} (r : Recorded p U F 0) (v : V.small F) (h : Through U V F j) :
    ∃ q, Recorded q V F 0 ∧ Sparse.sample p j = Sparse.sample q j := by
  let q := pairs V F v 0
  have z (i : ℕ) (b : i ≤ j) : p i = q i := by
    obtain ⟨Q,a,g⟩ := r.data i
    rw [g]
    simp only [q,pairs,Factor.counterPair,sub_zero]
    exact gate r.small v a Normal.aligned_one (h.gap b).symm
  exact ⟨q,records _ _ _ r.angle,Prod.ext (z 0 (Nat.zero_le _)) (z j le_rfl)⟩

def Keeps (U V : Factor G) (L : List (Flash G)) (j : ℕ) :=
  ∀ F ∈ L, Through U V F j

theorem retain {z : Span.Frame} (m : Models U F j z) :
    ∃ L : List (Flash G), ∀ V : Factor G, (∀ X, V.small X) →
      Keeps U V L j → Models V F j z := by
  obtain ⟨A,C,p,q,r,a,b,c,e⟩ := m
  refine ⟨[A,F,C],fun V t h => ?_⟩
  have n := h F (by simp)
  obtain ⟨p',pa,u⟩ := remember a (t _) (h A (by simp))
  obtain ⟨q',qb,w⟩ := remember b.1 (t _) n
  obtain ⟨r',rc,v⟩ := remember c (t _) (h C (by simp))
  refine ⟨A,C,p',q',r',pa,⟨qb,n.long (t F) (Nat.le_succ j) b.2.1,
    n.long (t F) le_rfl b.2.2⟩,rc,?_⟩
  rw [e,Sparse.extract,Sparse.extract,u,w,v]

def Realizes (U : Factor G) (A B C : Flash G) (j : ℕ) (z : Evidence) :=
  A.s = B.s ∧ B.s = C.s ∧
    Models U A j z.1 ∧ Models U B j z.2.1 ∧ Models U C j z.2.2

def trials (L : List (Flash G)) (j : ℕ) (k : Fin L.length × Fin (j+2)) :=
  imageAt (L.get k.1) k.2.val

theorem keep {L : List (Flash G)} (h : MatchAll U (trials L j) V) : Keeps U V L j := by
  intro F p i x
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp p
  exact h (a,⟨i,Nat.lt_succ_of_le x⟩)

theorem capture {z : Evidence} (h : Realizes U A B C j z) :
    ∃ L : List (Flash G), ∀ V : Factor G, (∀ X, V.small X) →
      MatchAll U (trials L j) V → Realizes V A B C j z := by
  obtain ⟨v,w,a,b,c⟩ := h
  obtain ⟨X,x⟩ := retain a
  obtain ⟨Y,y⟩ := retain b
  obtain ⟨Z,t⟩ := retain c
  refine ⟨X++Y++Z,fun V g e => ?_⟩
  have q := keep e
  exact ⟨v,w,x V g (fun F p => q F (by simp [p])),y V g (fun F p => q F (by simp [p])),
    t V g (fun F p => q F (by simp [p]))⟩

end
end Theory.EventGeometry.Spherical.Radial.Perturb
