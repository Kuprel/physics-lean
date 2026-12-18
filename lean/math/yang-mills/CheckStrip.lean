import CheckColorWalk

/-!
# Disjoint spatial plaquettes reached from a common base point

One spatial line provides the paths to the squares. A copy of the
whole strip uses the same links for every walk duration.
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

variable {k : ℕ}

def row (x : Site c) (i : ℕ) : Site c := x + i • step 0

def tile (x : Site c) : Fin 5 → Bond c :=
  ![(x,0),(x,1),(x+step 1,2),(x+step 2,1),(x,2)]

theorem tile_inj (a : 1 < c.val) (x : Site c) : Function.Injective (tile x) := by
  have : Fact (1 < c.val) := ⟨a⟩
  have h (i : Axis) : (step i : Site c) ≠ 0 := by
    intro b
    have t := congrFun b i
    simp at t
  intro i j e
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | simp [tile, h] at e

theorem tile_plane (x : Site c) (b : Fin 5) (i : Axis) (a : i ≠ 1) (d : i ≠ 2) :
    (tile x b).1 i = x i := by
  fin_cases b <;> simp [tile,a,d]

abbrev Strip (k : ℕ) := Fin k × Fin 5

def slot (x : Site c) (j : Strip k) : Bond c := tile (row x j.1.val) j.2

theorem slot_position (x : Site c) (j : Strip k) :
    (slot x j).1 0 = x 0 + j.1.val := by
  rw [slot,tile_plane _ _ _ (by decide) (by decide)]
  simp [row]

theorem slot_time (x : Site c) (j : Strip k) :
    (slot x j).1 timeAxis = x timeAxis := by
  rw [slot,tile_plane _ _ _ (by decide) (by decide)]
  simp [row,show timeAxis ≠ 0 by decide]

theorem slot_inj (x : Site c) (a : k < c.val) :
    Function.Injective (slot (k := k) x) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ e
  have b : (i.val : Per c) = (j.val : Per c) := by
    have d := congrArg (fun y : Bond c => y.1 0) e
    simp only [slot_position,add_right_inj] at d
    exact d
  have eq : i = j := by
    have f := congrArg ZMod.val b
    rw [ZMod.val_natCast_of_lt (i.isLt.trans a),ZMod.val_natCast_of_lt (j.isLt.trans a)] at f
    exact Fin.ext f
  subst j
  have v : 1 < c.val := by have := i.isLt; omega
  have u : p = q := tile_inj v (row x i.val) e
  rw [u]

def strip (a : k < c.val) (x : Site c) : Strip k ↪ Bond c := ⟨slot x,slot_inj x a⟩

theorem strip_disjoint (a : k < c.val) (x y : Site c)
    (d : height y < height x) : Disjoint (range (strip a x)) (range (strip a y)) := by
  apply disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,e⟩
  have b := congrArg (fun z : Bond c => z.1 timeAxis) e
  change (slot y j).1 timeAxis = (slot x i).1 timeAxis at b
  rw [slot_time,slot_time] at b
  exact d.ne (congrArg WilsonLocal.circle b)

def stem : ℕ → Walk
  | 0 => []
  | i+1 => stem i ++ [posDir 0]

theorem stem_length (i : ℕ) : (stem i).length = i := by
  induction i with
  | zero => rfl
  | succ i h => simp [stem,h]

theorem stem_stop (x : Site c) (i : ℕ) : stop x (stem i) = row x i := by
  induction i with
  | zero => simp [stem,stop,row]
  | succ i h =>
    rw [stem,stop_append,h]
    simp only [stop,Step.vec_pos,row,succ_nsmul,add_assoc]

def excursion (i : ℕ) : Walk := stem i ++ (square 1 2 ++ YM.Lattice.reverse (stem i))

theorem excursion_length (i : ℕ) : (excursion i).length = 2*i+4 := by
  simp [excursion,YM.Lattice.reverse,square,stem_length]
  omega

theorem excursion_stop (x : Site c) (i : ℕ) : stop x (excursion i) = x := by
  rw [excursion,stop_append,stop_append,square_stop,reverse_stop]

theorem excursion_product (x : Site c) (U : Config G c) (i : ℕ) :
    travel U x (excursion i) =
      travel U x (stem i) * travel U (row x i) (square 1 2) * (travel U x (stem i))⁻¹ := by
  rw [excursion,travel_append,travel_append,square_stop,travel_reverse,stem_stop,mul_assoc]

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.slot_inj
#print axioms WilsonPublicCheck.Blocking.strip_disjoint
#print axioms WilsonPublicCheck.Blocking.excursion_stop
#print axioms WilsonPublicCheck.Blocking.excursion_product
