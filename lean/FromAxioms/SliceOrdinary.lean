import FromAxioms.SliceTube

/-!
# Euclidean products at labeled time gaps

The same lattice state computes all Gram entries. Time zero can lie
between any adjacent insertions, and any number of labels can be
absent. An absent label represents a coincident time.
-/
namespace FromAxioms.BulkTransport.Agree
open BulkState (algebra state)
open SmearFourth (Weak)
noncomputable section
variable {t : ℝ} {ht : Weak t} {x y z w : algebra ht}

theorem refl (x : algebra ht) : Agree ht x x := fun _ => rfl
theorem symm (a : Agree ht x y) : Agree ht y x := fun b => (a b).symm
theorem trans (a : Agree ht x y) (b : Agree ht y z) : Agree ht x z :=
  fun q => (a q).trans (b q)

theorem mul (a : Agree ht x y) (b : Agree ht z w) : Agree ht (x*z) (y*w) := by
  intro q
  rw [mul_assoc,a,mul_left_comm,b,mul_left_comm,mul_assoc]

theorem add (a : Agree ht x y) (b : Agree ht z w) : Agree ht (x+z) (y+w) := by
  intro q
  rw [add_mul,add_mul,map_add,map_add,a,b]

theorem smul (a : Agree ht x y) (c : ℝ) : Agree ht (c • x) (c • y) := by
  intro q
  rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,a]

theorem eq (a : Agree ht x y) : state ht x = state ht y := by simpa using a 1

theorem act (a : Agree ht x y) (p : BulkSymmetry.Motion) :
    Agree ht (BulkSymmetry.Motion.act ht p x) (BulkSymmetry.Motion.act ht p y) :=
  SlabCutoff.move ht p a

end
end FromAxioms.BulkTransport.Agree

namespace FromAxioms.SliceOrdinary
open BulkState (algebra state)
open BulkTransport (Agree)
open BulkSymmetry (Motion mirror)
open SliceField (field Profile)
open SliceSections (sectionAt)
open SliceChain SliceTube
open SmearFourth (Weak)
open FieldProducts (Packet)
open ScalarTransfer (Model)
open ForwardShift (T tick)
open BulkPackets (clock)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} (ht : Weak t) {ι : Type}

def product (s : ι → ℝ) (d : ℝ) : ℝ → Word ι → algebra ht
  | _, [] => 1
  | r, a::w => field ht (r+d*fill s a.1) (sectionAt 0 a.2) *
      product s d (r+d*fill s a.1) w

theorem affine (s : ι → ℝ) (p : Motion) {a b : ℝ}
    (h : ∀ r g, Agree ht (Motion.act ht p (field ht r g)) (field ht (a*r+b) g))
    (d r : ℝ) (w : Word ι) :
    Agree ht (Motion.act ht p (product ht s d r w)) (product ht s (a*d) (a*r+b) w) := by
  induction w generalizing r with
  | nil => exact fun _ => rfl
  | cons j w ih =>
    rw [product,product,Motion.mul,
      show a*r+b+a*d*fill s j.1 = a*(r+d*fill s j.1)+b by ring]
    exact (h _ _).mul (ih _)

theorem reflected (s : ι → ℝ) (w : Word ι) :
    Agree ht (Motion.act ht mirror (product ht s 1 0 w)) (product ht s (-1) 0 w) := by
  simpa only [mul_one,mul_zero,add_zero] using
    affine ht s mirror (a := -1) (b := 0)
      (fun r g => by simpa using SliceMotion.reflection ht r g) 1 0 w

theorem later (s : ι → ℝ) (w : Word ι) {u : ℝ} (hu : 0 ≤ u) :
    Agree ht (T ht (clock u) (product ht s 1 0 w)) (product ht s 1 u w) := by
  simpa only [T,one_mul,zero_add] using affine ht s (tick (clock u)) (a := 1) (b := u)
    (fun r g => by rw [one_mul]; exact SliceMotion.advance ht hu r g) 1 0 w

theorem assembled (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (w : Word ι) :
    Agree ht (assemble ht s w).val (product ht s 1 0 w) := by
  induction w with
  | nil => exact fun _ => rfl
  | cons a w ih =>
    let u := fill s a.1
    have p := nonneg hs a.1
    have h := (ih.act (tick (clock u))).trans (later ht s w p)
    have k := SliceMotion.advance ht p 0 (sectionAt 0 a.2)
    rw [zero_add] at k
    rw [assemble_cons ht s hs,product,one_mul,zero_add]
    change Agree ht (Motion.act ht (tick (clock u))
      (field ht 0 (sectionAt 0 a.2) * (assemble ht s w).val)) _
    rw [Motion.mul]
    exact k.mul h

variable {ht} (A : Model ht)

theorem gram [Fintype ι] (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (u v : Word ι) :
    ⟪euclidean A u s,euclidean A v s⟫_ℂ =
      (state ht (product ht s (-1) 0 u * product ht s 1 0 v) : ℂ) := by
  rw [euclidean,euclidean,SliceLift.matrix,PositiveTime.symm,PositiveTime.pairing,mul_comm]
  exact congrArg Complex.ofReal ((((assembled ht s hs u).act mirror).trans
    (reflected ht s u)).mul (assembled ht s hs v)).eq

end
end FromAxioms.SliceOrdinary
