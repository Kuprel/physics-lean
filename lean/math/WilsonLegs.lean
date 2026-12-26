import math.WilsonWeave
import math.WilsonRoutes

/-!
# Straight pieces in both directions

A position x assigns a natural number to every axis. `leg x a t` is the straight route along the
axis a from the coordinate x a to the coordinate t, up or down. `turnback r l` is the route l,
reflected at the plane x₁ = r/2 and run backwards.
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite Theory.WilsonStrongCoupling
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep Theory.WilsonCharge
open Theory.WilsonRoutes hiding site
noncomputable section

/-! ## Legs -/

section
variable [Extra]

/-- The site with given coordinates. -/
def pos (x : Axis → ℕ) : Axis → ℤ := fun a => x a

theorem pos_up (x : Axis → ℕ) (a : Axis) {t n : ℕ} (h : x a + n = t) :
    pos x + n • unit a = pos (Function.update x a t) := by
  funext b
  rw [Pi.add_apply,WilsonStaircase.unit_steps]
  by_cases k : b = a
  · subst k
    simp [pos,← h]
  simp [pos,k]

/-- The straight route along the axis a to the coordinate t. -/
def leg (x : Axis → ℕ) (a : Axis) (t : ℕ) : List Step :=
  if x a ≤ t then lift a (pos x) (t - x a) else drop a (pos (Function.update x a t)) (x a - t)

theorem leg_route (x : Axis → ℕ) (a : Axis) (t : ℕ) :
    Route (pos x) (leg x a t) (pos (Function.update x a t)) := by
  unfold leg
  split_ifs with h
  · have r := lift_route a (pos x) (t - x a)
    rwa [pos_up x a (Nat.add_sub_cancel' h)] at r
  have r := drop_route a (pos (Function.update x a t)) (x a - t)
  rwa [pos_up (t := x a) _ a (by rw [Function.update_self]; omega),Function.update_idem,
    Function.update_eq_self] at r

theorem leg_nodup (x : Axis → ℕ) (a : Axis) (t : ℕ) : ((leg x a t).map Prod.fst).Nodup := by
  unfold leg
  split_ifs
  · exact lift_nodup _ _ _
  exact drop_nodup _ _ _

theorem lift_length (a : Axis) (p : Axis → ℤ) (n : ℕ) : (lift a p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [WilsonRoutes.lift,List.length_append,ih]; rfl

theorem drop_length (a : Axis) (p : Axis → ℤ) (n : ℕ) : (drop a p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [drop,List.length_cons,ih]

theorem leg_length (x : Axis → ℕ) (a : Axis) (t : ℕ) :
    (leg x a t).length = (t - x a) + (x a - t) := by
  unfold leg
  split_ifs with h
  · rw [lift_length]; omega
  rw [drop_length]; omega

/-- The links of a leg. -/
theorem mem_leg {x : Axis → ℕ} {a : Axis} {t : ℕ} {e : Cell} (h : e ∈ (leg x a t).map Prod.fst) :
    e.2 = a ∧ (∀ b, b ≠ a → e.1 b = x b) ∧ (min (x a) t : ℕ) ≤ e.1 a ∧
      e.1 a < (max (x a) t : ℕ) := by
  have key {y : Axis → ℕ} {n i : ℕ} (hi : i < n) (k : e = (pos y + i • unit a,a))
      (off : ∀ b, b ≠ a → y b = x b) : e.2 = a ∧ (∀ b, b ≠ a → e.1 b = x b) ∧ e.1 a = y a + i := by
    subst k
    refine ⟨rfl,fun b hb => ?_,?_⟩
    · change (pos y + i • unit a) b = _
      rw [Pi.add_apply,WilsonStaircase.unit_steps,ite_eq_right hb,add_zero,pos,off b hb]
    change (pos y + i • unit a) a = _
    rw [Pi.add_apply,WilsonStaircase.unit_steps,ite_eq_left rfl,pos]
  unfold leg at h
  split_ifs at h with q
  · obtain ⟨i,hi,k⟩ := mem_lift h
    obtain ⟨s,o,v⟩ := key hi k fun _ _ => rfl
    exact ⟨s,o,by omega,by omega⟩
  obtain ⟨i,hi,k⟩ := mem_drop h
  obtain ⟨s,o,v⟩ := key hi k fun b hb => Function.update_of_ne hb _ _
  rw [Function.update_self] at v
  exact ⟨s,o,by omega,by omega⟩

section
variable {G : Type} [Group G]

theorem hol_leg (x : Axis → ℕ) (a : Axis) (t : ℕ) (z : Cell → G) : hol (leg x a t) z =
    if x a ≤ t then path a (pos x) (t - x a) z
      else (path a (pos (Function.update x a t)) (x a - t) z)⁻¹ := by
  unfold leg
  split_ifs
  · exact hol_lift _ _ _ _
  exact hol_drop _ _ _ _

/-- A leg extends the straight path from the coordinate 0. -/
theorem path_leg {x : Axis → ℕ} {a : Axis} (h : x a = 0) (n t : ℕ) (z : Cell → G) :
    path a (pos x) n z * hol (leg (Function.update x a n) a t) z = path a (pos x) t z := by
  have e (m : ℕ) : pos (Function.update x a m) = pos x + m • unit a :=
    (pos_up x a (by rw [h,zero_add])).symm
  rw [hol_leg,Function.update_self,Function.update_idem]
  split_ifs with q
  · rw [e,← path_add,Nat.add_sub_cancel' q]
  rw [e]
  have k := path_add a (pos x) t (n-t) z
  rw [Nat.add_sub_cancel' (by omega)] at k
  rw [k,mul_inv_cancel_right]

end

/-! ## Reflected routes -/

/-- The reflection of the slab 0 ≤ x₁ ≤ r on links. -/
def flip (r : ℕ) (e : Cell) : Cell := moved (ahead r) (facing e)

/-- The reflection of the slab 0 ≤ x₁ ≤ r on sites. -/
def across (r : ℕ) (p : Axis → ℤ) : Axis → ℤ := Function.update p 1 (r - p 1)

theorem flip_axis (r : ℕ) (e : Cell) : (flip r e).2 = e.2 := rfl

theorem ahead_ne (r : ℕ) {b : Axis} (h : b ≠ 1) : (ahead r : Axis → ℤ) b = 0 := by
  simp [ahead,unit,h]

theorem flip_ne (r : ℕ) (e : Cell) {b : Axis} (h : b ≠ 1) : (flip r e).1 b = e.1 b := by
  change Function.update e.1 1 _ b + ahead r b = _
  rw [Function.update_of_ne h,ahead_ne r h,add_zero]

theorem flip_side (r : ℕ) (e : Cell) :
    (flip r e).1 1 = if e.2 = 1 then r - e.1 1 - 1 else r - e.1 1 := by
  simp only [flip,moved,facing,Pi.add_apply,Function.update_self,ahead_side]
  split_ifs <;> ring

theorem flip_flip (r : ℕ) (e : Cell) : flip r (flip r e) = e := by
  refine Prod.ext (funext fun b => ?_) rfl
  by_cases h : b = 1
  · subst h
    rw [flip_side,flip_side,flip_axis]
    split_ifs <;> ring
  rw [flip_ne r _ h,flip_ne r _ h]

theorem flip_inj (r : ℕ) : Function.Injective (flip (r := r)) := fun e f h => by
  rw [← flip_flip r e,h,flip_flip]

/-- A step of the reflected route, run backwards. -/
def undo (r : ℕ) (a : Step) : Step := (flip r a.1,if a.1.2 = 1 then a.2 else !a.2)

/-- The reflected route, run backwards. -/
def turnback (r : ℕ) (l : List Step) : List Step := (l.map (undo r)).reverse

theorem across_add (r : ℕ) (p : Axis → ℤ) {a : Axis} (h : a ≠ 1) :
    across r (p + unit a) = across r p + unit a := by
  have u : (unit a : Axis → ℤ) 1 = 0 := by simp [unit,h.symm]
  funext b
  by_cases k : b = 1
  · subst k
    simp only [across,Function.update_self,Pi.add_apply,u,add_zero]
  simp only [across,Function.update_of_ne k,Pi.add_apply]

theorem across_side (r : ℕ) (p : Axis → ℤ) : across r (p + unit 1) + unit 1 = across r p := by
  have u : (unit 1 : Axis → ℤ) 1 = 1 := by simp [unit]
  funext b
  by_cases k : b = 1
  · subst k
    simp only [across,Function.update_self,Pi.add_apply,u]
    ring
  have v : (unit 1 : Axis → ℤ) b = 0 := by simp [unit,k]
  simp only [across,Function.update_of_ne k,Pi.add_apply,v,add_zero]

theorem flip_base (r : ℕ) (e : Cell) :
    (flip r e).1 = if e.2 = 1 then across r (e.1 + unit 1) else across r e.1 := by
  have u : (unit 1 : Axis → ℤ) 1 = 1 := by simp [unit]
  funext b
  by_cases k : b = 1
  · subst k
    rw [flip_side]
    split_ifs <;> simp only [across,Function.update_self,Pi.add_apply,u]
    ring
  rw [flip_ne r _ k]
  have v : (unit 1 : Axis → ℤ) b = 0 := by simp [unit,k]
  split_ifs <;> simp only [across,Function.update_of_ne k,Pi.add_apply,v,add_zero]

theorem undo_ends (r : ℕ) (a : Step) : source (undo r a) = across r (target a) ∧
    target (undo r a) = across r (source a) := by
  obtain ⟨⟨p,i⟩,b⟩ := a
  have fb := flip_base r (p,i)
  by_cases h : i = 1
  · subst h
    rw [ite_eq_left rfl] at fb
    have s := across_side r p
    cases b <;> simp only [undo,source,target,flip_axis,fb,s,ite_true,Bool.false_eq_true,ite_false,
      and_self]
  rw [ite_eq_right h] at fb
  have s := across_add r p h
  cases b <;> simp only [undo,source,target,flip_axis,fb,s,h,ite_true,Bool.false_eq_true,ite_false,
    Bool.not_true,Bool.not_false,and_self]

theorem turnback_route (r : ℕ) {p q : Axis → ℤ} {l : List Step} (h : Route p l q) :
    Route (across r q) (turnback r l) (across r p) := by
  induction h with
  | nil p => exact Route.nil _
  | @cons a l q _ ih =>
    obtain ⟨s,t⟩ := undo_ends r a
    rw [turnback,List.map_cons,List.reverse_cons]
    refine ih.append ?_
    rw [← s,← t]
    exact Route.cons (Route.nil _)

theorem turnback_names (r : ℕ) (l : List Step) :
    (turnback r l).map Prod.fst = ((l.map Prod.fst).map (flip r)).reverse := by
  rw [turnback,List.map_reverse,List.map_map,List.map_map]
  rfl

theorem turnback_nodup (r : ℕ) {l : List Step} (h : (l.map Prod.fst).Nodup) :
    ((turnback r l).map Prod.fst).Nodup := by
  rw [turnback_names,List.nodup_reverse]
  exact h.map (flip_inj r)

theorem mem_turnback {r : ℕ} {l : List Step} {e : Cell} :
    e ∈ (turnback r l).map Prod.fst ↔ flip r e ∈ l.map Prod.fst := by
  rw [turnback_names,List.mem_reverse,List.mem_map]
  constructor
  · rintro ⟨f,hf,rfl⟩
    rwa [flip_flip]
  exact fun h => ⟨_,h,flip_flip r e⟩

theorem turnback_length (r : ℕ) (l : List Step) : (turnback r l).length = l.length := by
  rw [turnback,List.length_reverse,List.length_map]

/-- The holonomy of the reflected route. -/
theorem hol_turnback {G : Type} [Group G] (r : ℕ) (l : List Step) (z : Cell → G) :
    hol l (reflectAlong 1 (shift (ahead r) z)) = (hol (turnback r l) z)⁻¹ := by
  induction l with
  | nil => simp [turnback,hol]
  | cons a l ih =>
    rw [turnback,List.map_cons,List.reverse_cons,hol_append,mul_inv_rev,hol,ih]
    refine congrArg (· * _) ?_
    have k : reflectAlong 1 (shift (ahead r) z) a.1 =
        if a.1.2 = 1 then (z (flip r a.1))⁻¹ else z (flip r a.1) := mirror_apply _ _
    rw [k]
    obtain ⟨⟨p,i⟩,b⟩ := a
    by_cases h : i = 1
    · subst h
      cases b <;> simp [undo,hol]
    cases b <;> simp [undo,hol,h]

end

end
end Theory.WilsonLoom
