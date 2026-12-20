import math.BMNWrapRotations
import math.BMNThreeFour

/-!
# Reducing a sum over all starting sites to a single cyclic wave
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Matrix ThreeLoop
variable {u : Line 2}

def gauge (β δ η z w r : ℝ) (F : PairState (Site 2)) (x y : Site 2) :=
  ∑ a, density β δ η z w r a (a+1) (a+2) (a+3) F x y

theorem gauge_eq (β δ η z w r : ℝ) (F : PairState (Site 2)) (x y : Site 2) :
    gauge β δ η z w r F x y =
      rotations β δ η z w r x (x+1) (x+2) (x+3) F x y := by
  let f (a : Site 2) := density β δ η z w r a (a+1) (a+2) (a+3) F x y
  have t : (∑ a, f a) = f (x+0) + f (x+1) + f (x+2) + f (x+3) := by
    rw [← Equiv.sum_comp (Equiv.addLeft x) f]
    exact Fin.sum_univ_four (fun a => f (x+ (show Site 2 from a)))
  change (∑ a, f a) = _
  rw [t,add_zero]
  simp only [f,rotations,add_assoc x,show (1:Site 2)+1 = 2 by decide,
    show (1:Site 2)+2 = 3 by decide,show (1:Site 2)+3 = 0 by decide,
    show (2:Site 2)+1 = 3 by decide,show (2:Site 2)+2 = 0 by decide,
    show (2:Site 2)+3 = 1 by decide,show (3:Site 2)+1 = 0 by decide,
    show (3:Site 2)+2 = 1 by decide,show (3:Site 2)+3 = 2 by decide,add_zero]

theorem gauge_action (hu : EvenLine u) (β δ η z w r : ℝ) (x y : Site 2) (h : x ≠ y) :
    gauge β δ η z w r (word u) x y =
      word ((-2*coefficient β δ z w r*(u 0-u 1)) • pattern4) x y := by
  rw [gauge_eq]
  have s := at_word hu x
  obtain ⟨p,hp,q⟩ := gap_exists (sub_ne_zero.mpr (Ne.symm h))
  rw [word_scale,show word pattern4 x y = read pattern4 p by rw [word,translate,q,at_span _ hp]]
  rw [sub_eq_iff_eq_add'] at q
  subst y
  rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl
  · rw [show spanGap 2 0 = 1 from rfl,s.row_1,show read pattern4 0 = 1 from rfl,mul_one]
  · rw [show spanGap 2 1 = 2 from rfl,s.row_2,show read pattern4 1 = -2 from rfl]
    ring
  rw [show spanGap 2 2 = 3 from rfl,s.row_3,show read pattern4 2 = 1 from rfl,mul_one]

end
end Theory.PlaneWave.Wrapping
