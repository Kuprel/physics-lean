import math.Reconstruction
import math.JointProducts
import math.StateFromTests
import math.PairRecords

namespace Theory.LaboratoryPairs
noncomputable section
open Set StateCount Laboratory Reconstruction Products TestCones JointProducts
open Postselection
open scoped TensorProduct

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
  (D : Dynamics L) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)

local notation "A" => (L.tests a)
local notation "B" => (L.tests b)
local notation "P" => (T a b ha hb)

structure Units (L : Labs T) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Prop where
  left : (L.tests a).total ∈ (L.tests a).tests
  right : (L.tests b).total ∈ (L.tests b).tests
  total : ∀ z, (L.tests b).total (slice ((T a b ha hb).table z) (L.tests a).total) =
    (L.tests (a*b)).total z

variable {ha hb} (u : Units L ha hb)

theorem reverse_odds (L : Labs T) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Odds (JointProducts.swap (T a b ha hb)) (L.tests b).tests (L.tests a).tests := by
  intro z hz f hf e he
  exact (read_swap _ e f) ▸ L.odds a b ha hb z hz e he f hf

def left (z : (observed D (a*b)).states) : (observed D a).states :=
  ⟨slice ((JointProducts.swap P).table z.val) (B).total,
    slice_mem _ _ _ (L.right a b ha hb) (reverse_odds L ha hb) _ z.property.1 _ u.right,
    (read_swap _ (A).total (B).total).symm.trans ((u.total z.val).trans z.property.2)⟩

def right (z : (observed D (a*b)).states) : (observed D b).states :=
  ⟨slice ((P).table z.val) (A).total,
    slice_mem _ _ _ (L.left a b ha hb) (L.odds a b ha hb) _ z.property.1 _ u.left,
    (u.total z.val).trans z.property.2⟩

theorem marginal (z : (observed D (a*b)).states) (e : Module.Dual ℝ (F a).Space) :
    (B).total (slice ((P).table z.val) e) = e (left D u z).val := read_swap _ _ _

def experiment : StateFromTests.Experiment (observed D a).states (observed D b).states
    (observed D (a*b)).states (observed D a).effects (observed D b).effects where
  left := left D u
  right := right D u
  read x e := e.val x.val
  bit y f := f.val y.val
  both z e f := f.val (slice ((P).table z.val) e.val)
  probLeft x e := (observed D a).valid _ e.property x.property
  probBit y f := (observed D b).valid _ f.property y.property
  yes z e f := by
    have hx := slice_mem _ _ _ (L.left a b ha hb) (L.odds a b ha hb) _
      z.property.1 _ e.property
    exact ⟨(B).valid _ f.property _ hx,((B).upper f.property hx).trans_eq (marginal D u z _)⟩
  no z e f := by
    have hx := slice_mem _ _ _ (L.left a b ha hb) (L.odds a b ha hb) _
      z.property.1 _ ((A).complement e.val e.property)
    have lo := (B).valid _ f.property _ hx
    have hi := (B).upper f.property hx
    rw [map_sub,map_sub] at lo
    rw [map_sub,map_sub,map_sub,u.total,show (L.tests (a*b)).total z.val = 1 from z.property.2,
      marginal D u z] at hi
    exact ⟨lo,hi⟩

end
end Theory.LaboratoryPairs
