import math.SliceRun

/-!
# Absolute complex times and the Gram identity

A path records absolute times. Successive differences are the inputs
of the semigroup. Moving one insertion across the inner product also
moves the origin, and the corresponding difference changes to its
reflected value. Iteration identifies every split with the same scalar
moment, including products of different lengths.
-/
namespace Theory.SlicePath
open SliceRun
open BulkDistribution (Test)

open ComplexClock (mirror)
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section

def path : ℂ → Row → Row
  | _, [] => []
  | p, (z,f)::u => (z-p,f)::path z u

def Origin (p : ℂ) (u : Row) := Regular (path p u)

theorem origin (p z : ℂ) (f : Test) (u : Row) :
    Origin p ((z,f)::u) ↔ Good (z-p) ∧ Origin z u := by
  rw [Origin,path,SliceRun.cons]; rfl

theorem at_head {z : ℂ} {u : Row} (h : Origin z u) (f : Test) : Origin z ((z,f)::u) :=
  (origin ..).mpr ⟨Or.inl (sub_self _),h⟩

theorem advance {p z : ℂ} (h : Good (z-p)) {u : Row} (q : Origin z u) :
    Origin p u := by
  match u with
  | [] => exact fun _ k => by cases k
  | (y,f)::v =>
    rw [origin] at q ⊢
    exact ⟨by rw [← sub_add_sub_cancel y z p]; exact q.1.add h,q.2⟩

def first : Row → ℂ
  | [] => 0
  | (z,_)::_ => z

def Ordered (u : Row) := Origin (first u) u

theorem ordered {p : ℂ} {u : Row} (h : Origin p u) : Ordered u := by
  match u with
  | [] => exact h
  | (z,f)::v => exact at_head ((origin ..).mp h).2 _

def reflected (u : Row) := (u.map fun a => (conj a.1,a.2)).reverse

def move (a : ℂ) (u : Row) : Row := u.map fun j => (j.1+a,j.2)

theorem translate (a p : ℂ) (u : Row) : path (p+a) (move a u) = path p u := by
  induction u generalizing p with
  | nil => rfl
  | cons j u ih =>
    obtain ⟨z,f⟩ := j
    change path (p+a) ((z+a,f)::move a u) = _
    rw [path,path,add_sub_add_right_eq_sub,ih]

end
end Theory.SlicePath
