import CheckLinkCost
import math.WilsonParallel

/-!
# Joint changes on alternating squares

Only the first side of each chosen plaquette changes. The strip
embeds without overlaps, and no Wilson face sees two such changes.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonWalk
namespace Blocking
open YM YM.Lattice YM.Wilson
open scoped Classical

variable {G : Gauge} {c : Side}

open WilsonResampling
variable {k : ℕ}

def evenSlot (j : Fin k) : Fin (2*k) := ⟨2*j.val,by omega⟩

def marked (k : ℕ) : Fin k ↪ Strip (2*k) where
  toFun j := (evenSlot j,1)
  inj' := by
    intro i j e
    change (evenSlot i, (1:Fin 5)) = (evenSlot j,1) at e
    have v := congrArg Fin.val (Prod.mk.inj e).1
    change 2*i.val=2*j.val at v
    exact Fin.ext (by omega)

def changes (a : 2*k < c.val) (x : Site c) := (marked k).trans (strip a x)

theorem face_slots (f : Panel c) (e : Bond c) (h : e ∈ (squareLinks c).links f) :
    ∃ j : ℕ, j ≤ 1 ∧ e.1 0 = f.1 0 + j := by
  have b (i : Axis) : ∃ j : ℕ, j ≤ 1 ∧ (f.1 + step i : Site c) 0 = f.1 0 + j := by
    by_cases u : 0 = i
    · exact ⟨1,le_rfl,by simp [u]⟩
    · exact ⟨0,zero_le_one,by simp [u]⟩
  simp only [squareLinks,WilsonLocal.Sides.links,WilsonLocal.grid,
    Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,zero_le_one,by simp⟩
  · exact b _
  · exact b _
  · exact ⟨0,zero_le_one,by simp⟩

theorem changes_separate (a : 2*k < c.val) (x : Site c) (f : Panel c)
    (i j : Fin k) (hi : changes a x i ∈ (squareLinks c).links f)
    (hj : changes a x j ∈ (squareLinks c).links f) : i = j := by
  obtain ⟨r,u,e⟩ := face_slots _ _ hi
  obtain ⟨s,w,b⟩ := face_slots _ _ hj
  have m (l : Fin k) : (changes a x l).1 0 = x 0 + ((2*l.val : ℕ) : Per c) :=
    slot_position x (marked k l)
  rw [m] at e b
  have h : ((2*i.val+s : ℕ) : Per c) = ((2*j.val+r : ℕ) : Per c) := by
    apply add_left_cancel (a:=x 0)
    rw [Nat.cast_add,Nat.cast_add,← add_assoc,← add_assoc,e,b,add_right_comm]
  have y := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at y
  exact Fin.ext (by omega)

theorem change_sum (a : 2*k < c.val) (x : Site c) (v : Fin k → G.El) (U : Config G c) :
    energy (parallel (changes a x) v * U) - energy U =
      ∑ j, (energy (kick (changes a x j) (v j) * U) - energy U) := by
  have e := parallel_action (changes a x) v (faceAction G c)
    (fun f => face_support (G:=G) f) (changes_separate a x) U
  simp only [energy_sum] at e
  exact e

theorem change_else (a : 2*k < c.val) (x : Site c) (v : Fin k → G.El)
    (i : Fin (2*k)) {b : Fin 5} (d : b ≠ 1) :
    parallel (changes a x) v (strip a x (i,b)) = 1 := by
  apply parallel_off
  rintro ⟨j,e⟩
  have f : marked k j = (i,b) := (strip a x).injective e
  exact d (congrArg Prod.snd f.symm)

theorem change_stem (a : 2*k < c.val) (x : Site c) (v : Fin k → G.El)
    (U : Config G c) (j : ℕ) :
    stemValue ((parallel (changes a x) v * U) ∘ strip a x) j =
      stemValue (U ∘ strip a x) j := by
  induction j with
  | zero => rfl
  | succ j h =>
    by_cases u : j < 2*k <;> simp only [stemValue,h,u,dite_eq_left,dite_eq_right,not_false_eq_true]
    simp [change_else a x v _ (by decide : (0:Fin 5) ≠ 1)]

theorem change_loop (a : 2*k < c.val) (x : Site c) (v : Fin k → G.El)
    (U : Config G c) (j : Fin k) :
    let P := stemValue (U ∘ strip a x) (evenSlot j).val
    loops ((parallel (changes a x) v * U) ∘ strip a x) (evenSlot j) =
      (P*v j*P⁻¹) * loops (U ∘ strip a x) (evenSlot j) := by
  have h : parallel (changes a x) v (strip a x (evenSlot j,1)) = v j :=
    parallel_at (changes a x) v j
  dsimp only
  rw [loops,loops,change_stem]
  simp only [Function.comp_apply,Pi.mul_apply,h,
    change_else a x v _ (by decide : (2:Fin 5) ≠ 1),
    change_else a x v _ (by decide : (3:Fin 5) ≠ 1),
    change_else a x v _ (by decide : (4:Fin 5) ≠ 1)]
  group

theorem change_outside (a : 2*k < c.val) (x : Site c) (v : Fin k → G.El)
    {w : C(Config G c,ℝ)} (u : Uses (range (strip a x))ᶜ w) (U : Config G c) :
    w (parallel (changes a x) v * U) = w U :=
  u.parallel_eq _ v (fun j o => o ⟨marked k j,rfl⟩) U

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.changes_separate
#print axioms WilsonPublicCheck.Blocking.change_sum
#print axioms WilsonPublicCheck.Blocking.change_stem
#print axioms WilsonPublicCheck.Blocking.change_loop
