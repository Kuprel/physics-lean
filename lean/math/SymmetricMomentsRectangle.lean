import math.SymmetricMomentsBands
import math.SymmetricMomentsIncreasing

/-!
# Exact compatibility with closed error bars

At most one evaluation of the boundary function is needed. The
exceptional point (1,1) matters for a collapsed interval.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {a b x y z t u v : ℝ}
variable {I J : Band}

def pass (a b : ℝ) (I J : Band) :=
  (1 ∈ I.carrier ∧ 1 ∈ J.carrier) ∨
  (I.lo < 1 ∧ J.lo < 1 ∧ J.lo < I.hi ∧ I.lo ≤ ceiling a b (min J.hi 1))

theorem rectangle (p : 0 < a) (q : a < b) :
    (∃ x ∈ I.carrier, ∃ y ∈ J.carrier, accepts a b x y) ↔ pass a b I J := by
  constructor
  · rintro ⟨x,h,y,k,v⟩
    rcases (exact_edge p q (Band.positive h) (Band.positive k)).mp v with ⟨rfl,rfl⟩|⟨u,l,d⟩
    · exact Or.inl ⟨h,k⟩
    have e := Band.positive k
    have r := le_min k.2 u.le
    exact Or.inr ⟨(h.1.trans d).trans_lt (ceiling_lt p q e u),k.1.trans_lt u,
      k.1.trans_lt (l.trans_le h.2),(h.1.trans d).trans (ceiling_mono p q ⟨e,u.le⟩
        ⟨e.trans_le r,min_le_right _ _⟩ r)⟩
  rintro (⟨h,k⟩|⟨d,u,l,f⟩)
  · exact ⟨1,h,1,k,(exact_edge p q one_pos one_pos).mpr (Or.inl ⟨rfl,rfl⟩)⟩
  by_cases w : I.lo ≤ ceiling a b J.lo
  · let x := min I.hi (ceiling a b J.lo)
    have h : x ∈ I.carrier := ⟨le_min I.order w,min_le_left _ _⟩
    exact ⟨x,h,J.lo,⟨le_rfl,J.order⟩,(exact_edge p q (Band.positive h) J.pos).mpr
      (Or.inr ⟨u,lt_min l (ceiling_gt p (p.trans q) J.pos u),min_le_right _ _⟩)⟩
  have r := le_min J.order u.le
  have c : ContinuousOn (ceiling a b) (Icc J.lo (min J.hi 1)) :=
    (ceiling_cont a b).mono (fun _ h => ⟨J.pos.trans_le h.1,h.2.trans (min_le_right _ _)⟩)
  obtain ⟨y,k,e⟩ := intermediate_value_Icc r c
    (show I.lo ∈ Icc (ceiling a b J.lo) (ceiling a b (min J.hi 1)) from
      ⟨(lt_of_not_ge w).le,f⟩)
  have m := J.pos.trans_le k.1
  have n : y < 1 := (k.2.trans (min_le_right _ _)).lt_of_ne (by
    intro hy
    rw [hy,ceiling_one] at e
    exact d.ne e.symm)
  exact ⟨I.lo,⟨le_rfl,I.order⟩,y,⟨k.1,k.2.trans (min_le_left _ _)⟩,
    (exact_edge p q I.pos m).mpr
      (Or.inr ⟨n,(ceiling_gt p (p.trans q) m n).trans_eq e,e.ge⟩)⟩

def compatible (P Q R S : Band) (F : ℝ → ℝ → ℝ → ℝ → Prop) :=
  ∃ p ∈ P.carrier, ∃ q ∈ Q.carrier, ∃ r ∈ R.carrier, ∃ s ∈ S.carrier, F p q r s

theorem interval_test (ha : 0 < a) (hb : a < b)
    (P Q R S : Band) (F : ℝ → ℝ → ℝ → ℝ → Prop)
    (h : ∀ {p q r s}, 0 < p → 0 < q → 0 < r → 0 < s →
      (F p q r s ↔ accepts a b (p/q) (r/s))) :
    compatible P Q R S F ↔ pass a b (P.quotient Q) (R.quotient S) := by
  rw [← rectangle ha hb]
  constructor
  · rintro ⟨p,d,q,e,r,f,s,g,k⟩
    exact ⟨_,Band.lift_iff.mpr ⟨p,d,q,e,rfl⟩,_,Band.lift_iff.mpr ⟨r,f,s,g,rfl⟩,
      (h (Band.positive d) (Band.positive e) (Band.positive f) (Band.positive g)).mp k⟩
  rintro ⟨x,hx,y,hy,k⟩
  obtain ⟨p,d,q,e,rfl⟩ := Band.lift_iff.mp hx
  obtain ⟨r,f,s,g,rfl⟩ := Band.lift_iff.mp hy
  exact ⟨p,d,q,e,r,f,s,g,(h (Band.positive d) (Band.positive e)
    (Band.positive f) (Band.positive g)).mpr k⟩

end
end Theory.SymmetricMoments
