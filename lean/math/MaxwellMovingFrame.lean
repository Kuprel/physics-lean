import math.MaxwellPrincipal

/-!
# Time and space derivatives in a moving spatial frame
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

abbrev Triplet := Poynting.Field
abbrev Sextet := Hyperbolic.Vector Six
abbrev Array3 := Event → Mat

def eval3 (u : Triplet) (p : Event) : Space := fun i => u i p

def apply3 (M : Array3) (u : Triplet) : Triplet :=
  fun i => ∑ j, (fun p => M p i j) * u j

def dmatrix (d : Event) (M : Array3) (p : Event) : Mat :=
  of fun i j => dir d (fun x => M x i j) p

def Smooth3 (M : Array3) := ∀ i j, ContDiff ℝ ∞ (fun p => M p i j)

structure Frame where
  Z : Array3
  W : Array3
  z : Smooth3 Z
  w : Smooth3 W
  inv : ∀ p, Z p * W p = 1

variable {M N : Array3} {u v : Triplet}

theorem eval_apply3 (M u p) :
    eval3 (apply3 M u) p = M p *ᵥ eval3 u p := by
  ext i
  simp [eval3,apply3,Finset.sum_apply,mulVec,dotProduct]

theorem eval_ext {p} (h : ∀ i, u i p = v i p) : eval3 u p = eval3 v p := funext h

theorem field_ext (h : ∀ p, eval3 u p = eval3 v p) : u = v :=
  funext fun i => funext fun p => congrFun (h p) i

theorem Smooth3.mul (hm : Smooth3 M) (hn : Smooth3 N) :
    Smooth3 (fun p => M p * N p) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hm i k).mul (hn k j)

theorem Smooth3.transpose (hm : Smooth3 M) : Smooth3 (fun p => (M p)ᵀ) :=
  fun i j => hm j i

theorem Smooth3.derivative (hm : Smooth3 M) (d) : Smooth3 (dmatrix d M) :=
  fun i j => smooth_dir _ (hm i j)

theorem smooth_apply3 (hm : Smooth3 M) (hu : Regular u) : Regular (apply3 M u) :=
  fun i => smooth_sum Finset.univ (fun j => (hm i j).mul (hu j))

theorem eval_diff (hm : Smooth3 M) (hu : Regular u) (p d) :
    eval3 (diff d (apply3 M u)) p =
    dmatrix d M p *ᵥ eval3 u p + M p *ᵥ eval3 (diff d u) p := by
  ext i
  have h (j) : ContDiff ℝ ∞ ((fun x => M x i j) * u j) := (hm i j).mul (hu j)
  simp only [eval3,diff,apply3,dir_sum Finset.univ h,Finset.sum_apply,
    dir_product (hm i _) (hu _),dmatrix,of_apply,mulVec,dotProduct,
    Pi.add_apply,Finset.sum_add_distrib]

namespace Frame
variable (F : Frame)

theorem back (p) : F.W p * F.Z p = 1 := mul_eq_one_comm.mp (F.inv p)

def G : Array3 := fun p => gram (F.Z p)
theorem smooth_G : Smooth3 F.G := F.z.transpose.mul F.z

theorem pull (u : Triplet) : apply3 F.W (apply3 F.Z u) = u := by
  apply field_ext
  intro p
  rw [eval_apply3,eval_apply3,mulVec_mulVec,F.back,one_mulVec]

theorem push (u : Triplet) : apply3 F.Z (apply3 F.W u) = u := by
  apply field_ext
  intro p
  rw [eval_apply3,eval_apply3,mulVec_mulVec,F.inv,one_mulVec]

theorem constitutive (u : Triplet) :
    apply3 F.G u = apply3 (fun p => (F.Z p)ᵀ) (apply3 F.Z u) := by
  apply field_ext
  intro p
  rw [eval_apply3,eval_apply3,eval_apply3,mulVec_mulVec]
  rfl

theorem multiply_iff (p) {x y : Space} : F.Z p *ᵥ x = F.Z p *ᵥ y ↔ x = y := by
  refine ⟨fun h => ?_,congrArg _⟩
  simpa only [mulVec_mulVec,F.back,one_mulVec] using congrArg (fun z => F.W p *ᵥ z) h

theorem temporal (hu : Regular u) (p) :
    F.Z p *ᵥ eval3 (diff T (apply3 F.W u)) p =
    (F.Z p * dmatrix T F.W p) *ᵥ eval3 u p + eval3 (diff T u) p := by
  rw [eval_diff F.w hu,mulVec_add,mulVec_mulVec,mulVec_mulVec,F.inv,one_mulVec]

end Frame

end
end Theory.CurvedMaxwell
