import math.BMNHops
import math.BMNLine

/-!
# Reading the separation of two impurities on a cyclic trace
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Matrix
abbrev Site (J : ℕ) := ZMod (J+2)

def spanGap (J p : ℕ) : Site J := ((p+1:ℕ) : Site J)

variable {J : ℕ}

theorem span_val {p : ℕ} (hp : p ≤ J) : (spanGap J p).val = p+1 :=
  ZMod.val_natCast_of_lt (by omega)

theorem span_ne {p : ℕ} (hp : p ≤ J) : spanGap J p ≠ 0 :=
  ZMod.val_pos.mp (by rw [span_val hp]; omega)

theorem span_rev {p : ℕ} (hp : p ≤ J) : -(spanGap J p) = spanGap J (J-p) := by
  have : NeZero (spanGap J p) := ⟨span_ne hp⟩
  apply ZMod.val_injective
  rw [ZMod.val_neg_of_ne_zero,span_val hp,span_val (Nat.sub_le J p)]
  omega

theorem gap_exists {q : Site J} (hq : q ≠ 0) : ∃ p ≤ J, q = spanGap J p := by
  have l := ZMod.val_lt q
  have d := ZMod.val_pos.mpr hq
  refine ⟨q.val-1,by omega,?_⟩
  apply ZMod.val_injective
  rw [span_val (by omega)]
  omega

def cyclic (u : Line J) (q : Site J) := if q = 0 then 0 else read u (q.val-1)

theorem at_span (u : Line J) {p : ℕ} (hp : p ≤ J) :
    cyclic u (spanGap J p) = read u p := by
  rw [cyclic,ite_eq_right (span_ne hp),span_val hp,Nat.add_sub_cancel]

theorem EvenLine.cyclic_neg {u : Line J} (hu : EvenLine u) (q : Site J) :
    cyclic u (-q) = cyclic u q := by
  by_cases h : q = 0
  · simp [h]
  obtain ⟨p,hp,rfl⟩ := gap_exists h
  rw [span_rev hp,at_span u (Nat.sub_le J p),at_span u hp,hu p hp]

def word (u : Line J) := translate (cyclic u)

theorem EvenLine.identical {u : Line J} (hu : EvenLine u) : Identical (word u) :=
  translate_identical hu.cyclic_neg

theorem rotate_word (u : Line J) (a x y : Site J) : word u (x+a) (y+a) = word u x y := by
  simp [word,translate]

theorem recover (u : Line J) (i : Gap J) :
    word u 0 (spanGap J i.val) = u i := by
  rw [word,translate,sub_zero,at_span u (Nat.le_of_lt_succ i.isLt),read_val]

theorem faithful : Function.Injective (word (J := J)) := by
  intro u v h
  funext i
  rw [← recover u i,h,recover]


def CyclicPair (F : PairState (Site J)) : Prop :=
  Identical F ∧ (∀ a x y, F (x+a) (y+a) = F x y) ∧ (∀ x, F x x = 0)

theorem representation (F : PairState (Site J)) :
    CyclicPair F ↔ ∃! u : Line J, EvenLine u ∧ word u = F := by
  constructor
  · rintro ⟨swap,rot,diag⟩
    let u : Line J := fun i => F 0 (spanGap J i.val)
    have r (p : ℕ) (hp : p ≤ J) : read u p = F 0 (spanGap J p) := by
      rw [read_at _ hp]
    have even : EvenLine u := by
      intro p hp
      rw [r _ (Nat.sub_le J p),r _ hp,← span_rev hp,swap]
      simpa using (rot (spanGap J p) (-spanGap J p) 0).symm
    have eq : word u = F := by
      funext x y
      rw [word,translate]
      by_cases h : y-x = 0
      · rw [h,cyclic,ite_eq_left rfl,sub_eq_zero.mp h,diag]
      obtain ⟨p,hp,d⟩ := gap_exists h
      rw [d,at_span u hp,r _ hp,← d]
      simpa [sub_eq_add_neg] using rot (-x) x y
    exact ⟨u,⟨even,eq⟩,fun _ he => faithful (he.2.trans eq.symm)⟩
  · rintro ⟨u,⟨hu,rfl⟩,_⟩
    exact ⟨hu.identical,rotate_word u,fun x => by simp [word,translate,cyclic]⟩

end
end Theory.PlaneWave
