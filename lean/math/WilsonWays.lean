import math.WilsonReach

/-!
# The routes in a box

The cross section consists of the w^m sites with coordinates h : Fin m → Fin w on the m = d - 2
transverse axes. The route from h at x₁ = 0 to k at x₁ = w+1 first goes straight to a plane
x₁ = s with 1 ≤ s ≤ w, then changes the transverse coordinates one after the other, and then goes
straight on. Together with the reflected routes this is the loom `box` of `WilsonBox`.

A given link lies on at most n |Ω| of the n² |Ω| routes (`box_count`), where n = w^m.
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite Theory.WilsonStrongCoupling
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep Theory.WilsonCharge
open Theory.WilsonRoutes hiding site
noncomputable section

section
variable [Extra]

/-! ## Positions -/

/-- The transverse coordinates of a site of the cross section. -/
abbrev Deck (w : ℕ) : Type := Fin (Extra.D+1) → Fin w

variable {w : ℕ}

/-- The coordinate t on the axis 1 and the coordinates h on the next axes. -/
def put (t : ℕ) (h : Deck w) : Axis → ℕ := fun a =>
  if a.val = 1 then t else
    if q : 2 ≤ a.val then (h ⟨a.val-2,by have := a.isLt; omega⟩ : ℕ) else 0

theorem one_val : (1 : Axis).val = 1 := ax_val (i := 1) (by omega)

theorem put_zero (t : ℕ) (h : Deck w) : put t h 0 = 0 := rfl

theorem put_one (t : ℕ) (h : Deck w) : put t h 1 = t := ite_eq_left one_val

theorem ax_deck (i : Fin (Extra.D+1)) : (ax (i.val+2)).val = i.val+2 := ax_val (by omega)

theorem ax_deck_ne (i : Fin (Extra.D+1)) : ax (i.val+2) ≠ 1 ∧ ax (i.val+2) ≠ 0 := by
  have a := ax_deck i
  constructor <;> intro e
  · rw [e,one_val] at a; omega
  rw [e] at a
  exact absurd a (by simp)

theorem put_ax (t : ℕ) (h : Deck w) (i : Fin (Extra.D+1)) : put t h (ax (i.val+2)) = h i := by
  have a := ax_deck i
  rw [put,ite_eq_right (by omega),dite_eq_left (by omega)]
  exact congrArg (fun j => (h j : ℕ)) (Fin.ext (by simp only [a]; omega))

theorem put_le {t r : ℕ} (ht : t ≤ r) (hw : w ≤ r) (h : Deck w) (a : Axis) : put t h a ≤ r := by
  unfold put
  split_ifs with p q
  · exact ht
  · exact (h _).isLt.le.trans hw
  exact Nat.zero_le _

theorem axis_cases (a : Axis) : a = 0 ∨ a = 1 ∨ ∃ i : Fin (Extra.D+1), a = ax (i.val+2) := by
  have b := a.isLt
  rcases Nat.lt_or_ge a.val 2 with h | h
  · rcases (by omega : a.val = 0 ∨ a.val = 1) with k | k
    · exact Or.inl (Fin.ext k)
    exact Or.inr (Or.inl (Fin.ext (k.trans one_val.symm)))
  refine Or.inr (Or.inr ⟨⟨a.val-2,by omega⟩,Fin.ext ?_⟩)
  rw [ax_deck]
  dsimp only
  omega

theorem put_ext {t : ℕ} {h : Deck w} {x : Axis → ℕ} (x0 : x 0 = 0) (x1 : x 1 = t)
    (x2 : ∀ i : Fin (Extra.D+1), x (ax (i.val+2)) = h i) : x = put t h := by
  funext a
  rcases axis_cases a with k | k | ⟨i,k⟩ <;> subst k
  · exact x0
  · rw [put_one,x1]
  rw [put_ax,x2]

theorem put_side (t s : ℕ) (h : Deck w) : Function.update (put t h) 1 s = put s h :=
  put_ext (by rw [Function.update_of_ne (Ne.symm WilsonMidplane.apart),put_zero])
    (Function.update_self _ _ _) fun i => by rw [Function.update_of_ne (ax_deck_ne i).1,put_ax]

/-- The first j coordinates of k and the other coordinates of h. -/
def mix (j : ℕ) (h k : Deck w) : Deck w := fun i => if i.val < j then k i else h i

theorem mix_zero (h k : Deck w) : mix 0 h k = h := funext fun _ => ite_eq_right (Nat.not_lt_zero _)

theorem mix_full (h k : Deck w) : mix (Extra.D+1) h k = k := funext fun i => ite_eq_left i.isLt

theorem mix_next (s : ℕ) {j : ℕ} (hj : j < Extra.D+1) (h k : Deck w) :
    Function.update (put s (mix j h k)) (ax (j+2)) (put s k (ax (j+2))) = put s (mix (j+1) h k) := by
  have n := ax_deck_ne ⟨j,hj⟩
  refine put_ext (by rw [Function.update_of_ne n.2.symm,put_zero])
    (by rw [Function.update_of_ne n.1.symm,put_one]) fun i => ?_
  by_cases e : i.val = j
  · have e' : i = ⟨j,hj⟩ := Fin.ext e
    subst e'
    rw [Function.update_self]
    exact (put_ax s k ⟨j,hj⟩).trans (congrArg Fin.val (ite_eq_left (Nat.lt_succ_self _)).symm)
  have e' : ax (i.val+2) ≠ ax (j+2) := fun q => by
    have := congrArg Fin.val q
    rw [ax_deck i,ax_deck ⟨j,hj⟩] at this
    exact e (by simpa using this)
  rw [Function.update_of_ne e',put_ax,mix,mix]
  exact congrArg Fin.val (if_congr (by omega) rfl rfl)

/-! ## The routes -/

/-- The first j transverse coordinates are changed one after the other in the plane x₁ = s. -/
def cross (s : ℕ) (h k : Deck w) : ℕ → List Step
  | 0 => []
  | j+1 => cross s h k j ++ leg (put s (mix j h k)) (ax (j+2)) (put s k (ax (j+2)))

theorem cross_route (s : ℕ) (h k : Deck w) {j : ℕ} (hj : j ≤ Extra.D+1) :
    Route (pos (put s h)) (cross s h k j) (pos (put s (mix j h k))) := by
  induction j with
  | zero => rw [mix_zero]; exact Route.nil _
  | succ j ih =>
    refine (ih (by omega)).append ?_
    have r := leg_route (put s (mix j h k)) (ax (j+2)) (put s k (ax (j+2)))
    rwa [mix_next s (by omega)] at r

theorem mem_cross {s : ℕ} {h k : Deck w} {j : ℕ} (hj : j ≤ Extra.D+1) {e : Cell}
    (he : e ∈ (cross s h k j).map Prod.fst) : ∃ i : Fin (Extra.D+1), i.val < j ∧
      e.2 = ax (i.val+2) ∧ e.1 0 = 0 ∧ e.1 1 = s ∧ (∀ l, l < i → e.1 (ax (l.val+2)) = k l) ∧
        ∀ l, i < l → e.1 (ax (l.val+2)) = h l := by
  induction j with
  | zero => simp [cross] at he
  | succ j ih =>
    rw [cross,List.map_append,List.mem_append] at he
    rcases he with q | q
    · obtain ⟨i,a,b⟩ := ih (by omega) q
      exact ⟨i,by omega,b⟩
    let i : Fin (Extra.D+1) := ⟨j,by omega⟩
    obtain ⟨a,b,_,_⟩ := mem_leg q
    have n := ax_deck_ne i
    have o (l : Fin (Extra.D+1)) (hl : l ≠ i) :
        e.1 (ax (l.val+2)) = (mix j h k l : ℕ) := by
      rw [b _ fun q => hl (Fin.ext ?_),put_ax]
      have := congrArg Fin.val q
      rw [ax_deck l,ax_deck i] at this
      omega
    refine ⟨i,Nat.lt_succ_self _,a,?_,?_,fun l hl => ?_,fun l hl => ?_⟩
    · rw [b _ n.2.symm,put_zero]; rfl
    · rw [b _ n.1.symm,put_one]
    · rw [o l hl.ne,mix,ite_eq_left (show l.val < j from hl)]
    rw [o l hl.ne',mix,ite_eq_right (by have : i.val < l.val := hl; change j < _ at this; omega)]

theorem cross_nodup (s : ℕ) (h k : Deck w) {j : ℕ} (hj : j ≤ Extra.D+1) :
    ((cross s h k j).map Prod.fst).Nodup := by
  induction j with
  | zero => simp [cross]
  | succ j ih =>
    rw [cross,List.map_append,List.nodup_append]
    refine ⟨ih (by omega),leg_nodup _ _ _,fun a ha b hb q => ?_⟩
    subst q
    obtain ⟨i,l,e,_⟩ := mem_cross (by omega) ha
    have f := (mem_leg hb).1
    have := congrArg Fin.val (e.symm.trans f)
    rw [ax_deck i,ax_deck ⟨j,by omega⟩] at this
    dsimp only at this
    omega

theorem cross_length (s : ℕ) (h k : Deck w) (j : ℕ) (hj : j ≤ Extra.D+1) :
    (cross s h k j).length ≤ j * w := by
  induction j with
  | zero => simp [cross]
  | succ j ih =>
    rw [cross,List.length_append,leg_length,put_ax s _ ⟨j,by omega⟩,put_ax s _ ⟨j,by omega⟩,add_mul]
    have a := (mix j h k ⟨j,by omega⟩).isLt
    have b := (k ⟨j,by omega⟩).isLt
    have := ih (by omega)
    omega

/-- The route from h to k which changes the transverse coordinates in the plane x₁ = s+1. -/
def thread (h k : Deck w) (s : Fin w) : List Step :=
  leg (put 0 h) 1 (s.val+1) ++
    (cross (s.val+1) h k (Extra.D+1) ++ leg (put (s.val+1) k) 1 (w+1))

theorem thread_route (h k : Deck w) (s : Fin w) :
    Route (pos (put 0 h)) (thread h k s) (pos (put (w+1) k)) := by
  have a := leg_route (put 0 h) 1 (s.val+1)
  have b := cross_route (s.val+1) h k le_rfl
  have c := leg_route (put (s.val+1) k) 1 (w+1)
  rw [put_side] at a c
  rw [mix_full] at b
  exact a.append (b.append c)

/-- The links of a route. -/
theorem mem_thread {h k : Deck w} {s : Fin w} {e : Cell} (he : e ∈ (thread h k s).map Prod.fst) :
    e.1 0 = 0 ∧ ((e.2 = 1 ∧ 0 ≤ e.1 1 ∧ e.1 1 < s.val+1 ∧ ∀ l, e.1 (ax (l.val+2)) = h l) ∨
      (∃ i : Fin (Extra.D+1), e.2 = ax (i.val+2) ∧ e.1 1 = s.val+1 ∧
        (∀ l, l < i → e.1 (ax (l.val+2)) = k l) ∧ ∀ l, i < l → e.1 (ax (l.val+2)) = h l) ∨
      (e.2 = 1 ∧ s.val+1 ≤ e.1 1 ∧ e.1 1 < w+1 ∧ ∀ l, e.1 (ax (l.val+2)) = k l)) := by
  have n : (0 : Axis) ≠ 1 := Ne.symm WilsonMidplane.apart
  rw [thread,List.map_append,List.mem_append,List.map_append,List.mem_append] at he
  rcases he with q | q | q
  · obtain ⟨a,b,c,d⟩ := mem_leg q
    rw [put_one] at c d
    refine ⟨by rw [b 0 n,put_zero]; rfl,Or.inl ⟨a,?_,?_,fun l => by
      rw [b _ (ax_deck_ne l).1,put_ax]⟩⟩
    · omega
    push_cast at d
    omega
  · obtain ⟨i,_,a,b,c,d⟩ := mem_cross le_rfl q
    exact ⟨b,Or.inr (Or.inl ⟨i,a,by rw [c]; push_cast; rfl,d⟩)⟩
  obtain ⟨a,b,c,d⟩ := mem_leg q
  rw [put_one] at c d
  have := s.isLt
  refine ⟨by rw [b 0 n,put_zero]; rfl,Or.inr (Or.inr ⟨a,?_,?_,fun l => by
    rw [b _ (ax_deck_ne l).1,put_ax]⟩)⟩ <;> push_cast at c d <;> omega

theorem thread_nodup (h k : Deck w) (s : Fin w) : ((thread h k s).map Prod.fst).Nodup := by
  rw [thread,List.map_append,List.nodup_append,List.map_append,List.nodup_append]
  refine ⟨leg_nodup _ _ _,⟨cross_nodup _ _ _ le_rfl,leg_nodup _ _ _,fun a ha b hb q => ?_⟩,
    fun a ha b hb q => ?_⟩
  · subst q
    obtain ⟨i,_,x,_⟩ := mem_cross le_rfl ha
    exact (ax_deck_ne i).1 (x.symm.trans (mem_leg hb).1)
  subst q
  obtain ⟨x,_,_,y⟩ := mem_leg ha
  rcases List.mem_append.mp hb with p | p
  · obtain ⟨i,_,z,_⟩ := mem_cross le_rfl p
    exact (ax_deck_ne i).1 (z.symm.trans x)
  obtain ⟨_,_,z,_⟩ := mem_leg p
  rw [put_one] at y z
  have := s.isLt
  push_cast at y z
  omega

theorem thread_length (h k : Deck w) (s : Fin w) :
    (thread h k s).length ≤ (Extra.D+2) * (w+1) := by
  have a := cross_length (s.val+1) h k (Extra.D+1) le_rfl
  have b := s.isLt
  rw [thread,List.length_append,List.length_append,leg_length,leg_length,put_one,put_one]
  have c : (Extra.D+2) * (w+1) = (Extra.D+1) * w + w + 1 + (Extra.D+1) := by ring
  omega

end

end
end Theory.WilsonLoom
