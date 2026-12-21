import checks.CheckGapCost

/-!
# Commutation for unequal localization regions

Use the first spatial coordinate to measure separation. Time
displacement is subtracted once from the available distance.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

variable {A B : Op T} {d e : ℝ} {z : Spacetime}

def room (z : Spacetime) := |z 0| - |time z|

theorem room_neg (z : Spacetime) : room (-z) = room z := by
  simp [room,time]

theorem room_add (x z : Spacetime) :
    room x - (|z 0| + |time z|) ≤ room (x+z) := by
  unfold room time
  simp only [PiLp.add_apply]
  have e := abs_sub (x 0+z 0) (z 0)
  rw [add_sub_cancel_right] at e
  linarith only [e,abs_add_le (x timeAxis) (z timeAxis)]

theorem far {x y : Spacetime} (i : x ∈ region d) (j : y-z ∈ region e)
    (b : d+e ≤ room z) : x-y ∈ spacelike := by
  have a : |time x| + |x 0| < d := i 0
  have c : |time y-time z| + |y 0-z 0| < e := j 0
  have u : |x 0-y 0| ≤ ‖spatial (x-y)‖ := PiLp.norm_apply_le (spatial (x-y)) 0
  have l : |time (x-y)| < ‖spatial (x-y)‖ := by
    change |time x-time y| < _
    unfold room at b
    linarith only [a,c,u,b,abs_sub_le (x 0) (y 0) (z 0),abs_sub (x 0) (x 0-z 0),
      show |x 0-(x 0-z 0)| = |z 0| by rw [sub_sub_cancel],
      abs_sub (time x) (time y),abs_add_le (time y-time z) (time z),
      show |time y-time z+time z| = |time y| by rw [sub_add_cancel]]
  change time (x-y)^2 - ‖spatial (x-y)‖^2 < 0
  exact sub_neg.mpr (sq_lt_sq.mpr (l.trans_le (le_abs_self _)))

def atShift (h : T.Reconstructed) (z : Spacetime) (A : Op T) :=
  move h z * A * move h (-z)

theorem shift_mul (h : T.Reconstructed) (z : Spacetime) (A B : Op T) :
    atShift h z (A*B) = atShift h z A * atShift h z B := by
  have m : move h (-z) * move h z = 1 := by simpa only [neg_neg] using move_inverse h (-z)
  unfold atShift
  simp only [← mul_assoc]
  rw [mul_assoc (move h z * A) (move h (-z)) (move h z),m,mul_one]

theorem shift_pair (h : T.Reconstructed) (z : Spacetime) (p : Paired T A B) :
    Paired T (atShift h z A) (atShift h z B) := by
  intro v w
  simp only [atShift,Module.End.mul_apply]
  rw [move_adjoint h z,p,(move_adjoint h z).symm]

theorem shift_create (h : T.Reconstructed) (z : Spacetime) (A : Op T) :
    create T (atShift h z A) = T.theory.translations.operator z (create T A) := by
  rw [create,atShift,Module.End.mul_apply,move_vacuum]
  rfl

theorem field_exchange (h : T.Reconstructed) (i : LocalOp T d A)
    (b : d+e ≤ room z) (a : T.labels.carrier) (f : YangMills.TestFunction)
    (j : tsupport f ⊆ region e) :
    Commute A (T.theory.fields.field a
      (T.theory.poincare.onTests (T.theory.poincare.pureTranslation z) f)) := by
  induction i with
  | one => exact Commute.one_left _
  | field r g k =>
    apply LinearMap.ext
    exact h.axioms.w3.locality _ _ _ _ fun _ v _ w =>
      far (k v) (j (shifted_support T z f w)) b
  | add _ _ l r => exact l.add_left r
  | mul _ _ l r => exact l.mul_left r
  | smul c _ ih => exact ih.smul_left c

theorem distant (h : T.Reconstructed) (i : LocalOp T d A) (j : LocalOp T e B)
    (b : d+e ≤ room z) : Commute A (atShift h z B) := by
  induction j with
  | one => rw [atShift,mul_one,move_inverse]; exact Commute.one_right _
  | field a f k =>
    rw [atShift,move_field]
    exact field_exchange h i b _ _ k
  | add _ _ l r =>
    rw [atShift,mul_add,add_mul]
    exact l.add_right r
  | mul _ _ l r =>
    rw [shift_mul]
    exact l.mul_right r
  | smul c _ ih =>
    rw [atShift,mul_smul_comm,smul_mul_assoc]
    exact ih.smul_right c

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.room
#print axioms WilsonPublicCheck.Charge.room_neg
#print axioms WilsonPublicCheck.Charge.room_add
#print axioms WilsonPublicCheck.Charge.far
#print axioms WilsonPublicCheck.Charge.atShift
#print axioms WilsonPublicCheck.Charge.shift_mul
#print axioms WilsonPublicCheck.Charge.shift_pair
#print axioms WilsonPublicCheck.Charge.shift_create
#print axioms WilsonPublicCheck.Charge.field_exchange
#print axioms WilsonPublicCheck.Charge.distant
