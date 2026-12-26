import math.WilsonField
import math.WilsonComb
import math.WilsonStrongCoupling

/-!
# Transports along the axes

Let x be a field of group elements on the links. `leg x v c n` is the ordered product along n links
from the site v in the direction c, where n may be negative, and `way x v b` is the product along
the path from v to v + b which runs along the axes in increasing order. Both are compatible with
gauge transformations, translations, reflections and homomorphisms, and they depend only on the
links in the box spanned by the two ends of the path.
-/

set_option autoImplicit false

namespace Theory.WilsonKnit
open Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonComb Theory.WilsonStrongCoupling
noncomputable section

section
variable [Extra] {H H' : Type} [Group H] [Group H']

/-- The transport along n links from the site v in the direction c. -/
def leg (x : Cell → H) (v : Axis → ℤ) (c : Axis) (n : ℤ) : H :=
  walk (fun t => x (v + t • unit c,c)) n

variable (x : Cell → H) (v : Axis → ℤ) (c : Axis)

theorem leg_zero : leg x v c 0 = 1 := rfl

theorem leg_succ (n : ℤ) : leg x v c (n+1) = leg x v c n * x (v + n • unit c,c) := walk_succ _ n

theorem leg_one : leg x v c 1 = x (v,c) := by
  have a := leg_succ x v c 0
  rwa [zero_add,leg_zero,one_mul,zero_smul,add_zero] at a

theorem leg_add (m n : ℤ) : leg x v c (m+n) = leg x v c m * leg x (v + m • unit c) c n := by
  refine two_sided (p := fun n => leg x v c (m+n) = leg x v c m * leg x (v + m • unit c) c n)
    (by rw [add_zero,leg_zero,mul_one]) (fun n => ?_) n
  rw [← add_assoc,leg_succ,leg_succ,← mul_assoc,add_smul,add_assoc,mul_left_inj]

theorem leg_neg (n : ℤ) : leg x v c (-n) = (leg x (v - n • unit c) c n)⁻¹ := by
  have a := leg_add x v c (-n) n
  rw [neg_add_cancel,leg_zero,neg_smul,← sub_eq_add_neg] at a
  exact eq_inv_of_mul_eq_one_left a.symm

theorem leg_regauge (h : (Axis → ℤ) → H) (n : ℤ) :
    leg (regauge h x) v c n = h v * leg x v c n * (h (v + n • unit c))⁻¹ := by
  have a := walk_gauge (fun t => h (v + t • unit c)) (fun t => x (v + t • unit c,c)) n
  simp only [zero_smul,add_zero] at a
  rw [leg,leg,← a]
  congr 1
  funext t
  rw [regauge_apply,add_smul,one_smul,add_assoc]

theorem leg_shift (w : Axis → ℤ) (n : ℤ) : leg (shift w x) v c n = leg x (v + w) c n := by
  unfold leg
  congr 1
  funext t
  simp only [shift,add_right_comm]

theorem leg_map (φ : H →* H') (n : ℤ) : φ (leg x v c n) = leg (fun e => φ (x e)) v c n := by
  refine two_sided (p := fun n => φ (leg x v c n) = leg (fun e => φ (x e)) v c n)
    (by rw [leg_zero,leg_zero,map_one]) (fun n => ?_) n
  rw [leg_succ,leg_succ,map_mul,mul_left_inj]

theorem leg_path (n : ℕ) : leg x v c n = path c v n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ,leg_succ,path,ih]
    simp only [natCast_zsmul]

/-- The path from v along the axes of the list l. -/
def trek (b : Axis → ℤ) : List Axis → (Axis → ℤ) → H
  | [],_ => 1
  | c :: l,v => leg x v c (b c) * trek b l (v + b c • unit c)

/-- The transport from v to v + b along the axes in increasing order. -/
def way (b : Axis → ℤ) : H := trek x b (List.finRange _) v

/-- The displacement of the path along the axes of the list l. -/
def total (b : Axis → ℤ) (l : List Axis) : Axis → ℤ := (l.map fun c => b c • unit c).sum

theorem total_all (b : Axis → ℤ) : total b (List.finRange _) = b := by
  rw [total,← Fin.sum_univ_def]
  funext i
  simp [unit,Pi.single_apply]

theorem trek_regauge (h : (Axis → ℤ) → H) (b : Axis → ℤ) (l : List Axis) :
    trek (regauge h x) b l v = h v * trek x b l v * (h (v + total b l))⁻¹ := by
  induction l generalizing v with
  | nil => simp [trek,total]
  | cons c l ih =>
    rw [trek,trek,ih,leg_regauge]
    simp only [total,List.map_cons,List.sum_cons,← add_assoc]
    group

theorem way_regauge (h : (Axis → ℤ) → H) (b : Axis → ℤ) :
    way (regauge h x) v b = h v * way x v b * (h (v + b))⁻¹ := by
  rw [way,trek_regauge,total_all]
  rfl

theorem trek_shift (w b : Axis → ℤ) (l : List Axis) :
    trek (shift w x) b l v = trek x b l (v + w) := by
  induction l generalizing v with
  | nil => rfl
  | cons c l ih => rw [trek,trek,ih,leg_shift,add_right_comm]

theorem way_shift (w b : Axis → ℤ) : way (shift w x) v b = way x (v + w) b := trek_shift x v w b _

theorem trek_map (φ : H →* H') (b : Axis → ℤ) (l : List Axis) :
    φ (trek x b l v) = trek (fun e => φ (x e)) b l v := by
  induction l generalizing v with
  | nil => exact map_one φ
  | cons c l ih => rw [trek,trek,map_mul,ih,leg_map]

theorem way_map (φ : H →* H') (b : Axis → ℤ) : φ (way x v b) = way (fun e => φ (x e)) v b :=
  trek_map x v φ b _

theorem trek_zero (l : List Axis) : trek x 0 l v = 1 := by
  induction l generalizing v with
  | nil => rfl
  | cons c l ih => rw [trek,ih,Pi.zero_apply,leg_zero,one_mul]

theorem way_zero : way x v 0 = 1 := trek_zero x v _

/-! ## Reflections -/

/-- The reflection of a site. -/
def negate (a : Axis) (v : Axis → ℤ) : Axis → ℤ := Function.update v a (-v a)

theorem negate_apply (a i : Axis) (v : Axis → ℤ) : negate a v i = if i = a then -v i else v i := by
  unfold negate
  split_ifs with h
  · subst h; simp
  · simp [h]

theorem negate_add (a : Axis) (v w : Axis → ℤ) : negate a (v + w) = negate a v + negate a w := by
  funext i
  simp only [negate_apply,Pi.add_apply]
  split_ifs <;> ring

theorem negate_smul (a : Axis) (n : ℤ) (v : Axis → ℤ) : negate a (n • v) = n • negate a v := by
  funext i
  simp only [negate_apply,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring

theorem negate_negate (a : Axis) (v : Axis → ℤ) : negate a (negate a v) = v := by
  funext i
  simp only [negate_apply]
  split_ifs <;> simp

theorem negate_zero (a : Axis) : negate a 0 = 0 := by
  funext i
  simp [negate_apply]

theorem negate_unit_self (a : Axis) : negate a (unit a) = -unit a := by
  funext i
  by_cases h : i = a
  · subst h; simp [negate_apply]
  · simp [negate_apply,h,unit]

theorem negate_unit {a c : Axis} (h : c ≠ a) : negate a (unit c) = unit c := by
  funext i
  by_cases k : i = a
  · subst k; simp [negate_apply,unit,h.symm]
  · simp [negate_apply,k]

theorem reflect_same (a : Axis) (v : Axis → ℤ) :
    reflectAlong a x (v,a) = (x (negate a (v + unit a),a))⁻¹ := by
  simp only [reflectAlong,ite_true]
  congr 3
  funext i
  by_cases h : i = a
  · subst h; simp [negate_apply,unit]; ring
  · simp [negate_apply,h,unit]

theorem reflect_other {a c : Axis} (h : c ≠ a) (v : Axis → ℤ) :
    reflectAlong a x (v,c) = x (negate a v,c) := by
  simp only [reflectAlong,ite_eq_right h]
  rfl

theorem leg_reflect_other {a c : Axis} (h : c ≠ a) (v : Axis → ℤ) (n : ℤ) :
    leg (reflectAlong a x) v c n = leg x (negate a v) c n := by
  unfold leg
  congr 1
  funext t
  rw [reflect_other x h,negate_add,negate_smul,negate_unit h]

theorem leg_reflect_same (a : Axis) (v : Axis → ℤ) (n : ℤ) :
    leg (reflectAlong a x) v a n = leg x (negate a v) a (-n) := by
  refine two_sided (p := fun n => leg (reflectAlong a x) v a n = leg x (negate a v) a (-n))
    rfl (fun n => ?_) n
  have b := leg_succ x (negate a v) a (-(n+1))
  have e : negate a (v + n • unit a + unit a) = negate a v + (-(n+1)) • unit a := by
    rw [negate_add,negate_add,negate_smul,negate_unit_self]
    module
  rw [show -(n+1)+1 = -n by ring] at b
  rw [leg_succ,reflect_same,e,b]
  exact mul_inv_eq_iff_eq_mul.symm

theorem trek_reflect (a : Axis) (b : Axis → ℤ) (l : List Axis) (v : Axis → ℤ) :
    trek (reflectAlong a x) b l v = trek x (negate a b) l (negate a v) := by
  induction l generalizing v with
  | nil => rfl
  | cons c l ih =>
    rw [trek,trek,ih,negate_add,negate_smul]
    by_cases h : c = a
    · subst h
      rw [leg_reflect_same,negate_unit_self,negate_apply,ite_eq_left rfl,smul_neg,neg_smul]
    · rw [leg_reflect_other x h,negate_unit h,negate_apply,ite_eq_right h]

theorem way_reflect (a : Axis) (v b : Axis → ℤ) :
    way (reflectAlong a x) v b = way x (negate a v) (negate a b) := trek_reflect x a b _ v

/-! ## Locality -/

/-- The link e lies in the box between lo and hi. -/
def Within (lo hi : Axis → ℤ) (e : Cell) : Prop := lo ≤ e.1 ∧ e.1 + unit e.2 ≤ hi

/-- The fields x and y agree on the links of the box between lo and hi. -/
def Same {A : Type} (lo hi : Axis → ℤ) (x y : Cell → A) : Prop := ∀ e, Within lo hi e → x e = y e

theorem Same.mono {A : Type} {lo hi lo' hi' : Axis → ℤ} {x y : Cell → A} (h : Same lo hi x y)
    (a : lo ≤ lo') (b : hi' ≤ hi) : Same lo' hi' x y := fun e k => h e ⟨a.trans k.1,k.2.trans b⟩

variable {x} {y : Cell → H} {lo hi v b : Axis → ℤ} {c : Axis}

theorem step_le {v w : Axis → ℤ} {c : Axis} {s t : ℤ} (h : s ≤ t) (k : v + t • unit c ≤ w) :
    v + s • unit c ≤ w := fun i => by
  have a := k i
  have b : (0:ℤ) ≤ (unit c : Axis → ℤ) i := by
    by_cases j : i = c
    · subst j; simp [unit]
    · simp [unit,j]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at a ⊢
  nlinarith only [a,b,h]

theorem leg_ahead (h : Same lo hi x y) (a : lo ≤ v) (n : ℕ) (k : v + (n:ℤ) • unit c ≤ hi) :
    leg x v c n = leg y v c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ] at k
    have le : (n:ℤ) ≤ n+1 := by omega
    rw [Nat.cast_succ,leg_succ,leg_succ,ih (step_le le k),h _ ⟨?_,?_⟩]
    · intro i
      have z := a i
      have u : (0:ℤ) ≤ (unit c : Axis → ℤ) i := by
        by_cases j : i = c
        · subst j; simp [unit]
        · simp [unit,j]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      nlinarith only [z,u,Nat.cast_nonneg (α := ℤ) n]
    · rw [add_assoc,← add_one_zsmul]
      exact k

theorem leg_same (h : Same lo hi x y) {n : ℤ} (a : lo ≤ v) (a' : v ≤ hi) (k : lo ≤ v + n • unit c)
    (k' : v + n • unit c ≤ hi) : leg x v c n = leg y v c n := by
  rcases Int.eq_nat_or_neg n with ⟨m,rfl | rfl⟩
  · exact leg_ahead h a m k'
  · rw [neg_smul,← sub_eq_add_neg] at k
    rw [leg_neg,leg_neg,leg_ahead h k m (by rwa [sub_add_cancel])]

theorem trek_same (h : Same lo hi x y) (l : List Axis) (nd : l.Nodup) {v : Axis → ℤ} (a : lo ≤ v)
    (a' : v ≤ hi) (k : ∀ i ∈ l, lo i ≤ v i + b i ∧ v i + b i ≤ hi i) :
    trek x b l v = trek y b l v := by
  induction l generalizing v with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨hc,nd⟩ := List.nodup_cons.mp nd
    have e (i : Axis) : (v + b c • unit c) i = if i = c then v i + b i else v i := by
      by_cases j : i = c
      · subst j; simp [unit]
      · simp [unit,j]
    have s : lo ≤ v + b c • unit c := fun i => by
      rw [e]
      split_ifs with j
      · exact (k i (by simp [j])).1
      · exact a i
    have s' : v + b c • unit c ≤ hi := fun i => by
      rw [e]
      split_ifs with j
      · exact (k i (by simp [j])).2
      · exact a' i
    rw [trek,trek,leg_same h a a' s s',ih nd s s' fun i hi => by
      rw [e,ite_eq_right (show ¬i = c from fun j => hc (j ▸ hi))]
      exact k i (List.mem_cons_of_mem c hi)]

theorem way_same (h : Same lo hi x y) (a : lo ≤ v) (a' : v ≤ hi) (k : lo ≤ v + b) (k' : v + b ≤ hi) :
    way x v b = way y v b :=
  trek_same h _ (List.nodup_finRange _) a a' fun i _ => ⟨k i,k' i⟩

end

/-! ## Continuity -/

section
variable [Extra] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem leg_cont (v : Axis → ℤ) (c : Axis) (n : ℤ) :
    Continuous fun x : Cell → H => leg x v c n := by
  refine two_sided (p := fun n => Continuous fun x : Cell → H => leg x v c n) continuous_const
    (fun n => ?_) n
  simp only [leg_succ]
  have e : Continuous fun x : Cell → H => x (v + n • unit c,c) := continuous_apply _
  refine ⟨fun h => h.mul e,fun h => ?_⟩
  exact (h.mul e.inv).congr fun x => mul_inv_cancel_right _ _

theorem trek_cont (b : Axis → ℤ) (l : List Axis) (v : Axis → ℤ) :
    Continuous fun x : Cell → H => trek x b l v := by
  induction l generalizing v with
  | nil => exact continuous_const
  | cons c l ih => exact (leg_cont v c _).mul (ih _)

theorem way_cont (v b : Axis → ℤ) : Continuous fun x : Cell → H => way x v b := trek_cont b _ v

end

end
end Theory.WilsonKnit
