import math.WilsonLegs
import math.WilsonFar

/-!
# Distances between routes in a box

`rods n x` is the standard route to the site x, first along the axis 1, then along the axis 2, and
so on up to the axis n. If a leg along the axis a is added at the end, then it can be moved to its
place in the standard route past the legs along the axes a+1, …, n. Each move changes the holonomy by
a rectangular loop (`square_far`). So the new route is at the distance (n - a) η from the standard
route to the new site (`rods_far`), where η is the distance for the largest rectangle.
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite Theory.WilsonStrongCoupling
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep Theory.WilsonCharge
open Theory.WilsonRoutes hiding site
open Theory.WilsonFar Theory.WilsonTension
open scoped Matrix.Norms.Frobenius
noncomputable section

/-! ## The axes in order -/

section
variable [Extra]

/-- The axis with the number i. -/
def ax (i : ℕ) : Axis := Fin.ofNat (Extra.D + 3) i

theorem ax_val {i : ℕ} (h : i < Extra.D + 3) : (ax i).val = i := Nat.mod_eq_of_lt h

theorem ax_self (a : Axis) : ax a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)

theorem ax_one : ax 1 = 1 := rfl

/-- The coordinates on the axes 0, …, n only. -/
def low (n : ℕ) (x : Axis → ℕ) : Axis → ℕ := fun a => if a.val ≤ n then x a else 0

theorem low_next {n : ℕ} (h : n + 1 < Extra.D + 3) (x : Axis → ℕ) : low n x (ax (n+1)) = 0 := by
  rw [low,ax_val h,ite_eq_right (by omega)]

theorem low_succ {n : ℕ} (h : n + 1 < Extra.D + 3) (x : Axis → ℕ) :
    low (n+1) x = Function.update (low n x) (ax (n+1)) (x (ax (n+1))) := by
  funext b
  by_cases k : b = ax (n+1)
  · subst k
    rw [Function.update_self,low,ax_val h,ite_eq_left le_rfl]
  have k' : b.val ≠ n+1 := fun e => k (by rw [← e,ax_self])
  rw [Function.update_of_ne k,low,low]
  exact if_congr (by omega) rfl rfl

theorem low_update {n : ℕ} (x : Axis → ℕ) {a : Axis} (h : a.val ≤ n) (t : ℕ) :
    low n (Function.update x a t) = Function.update (low n x) a t := by
  funext b
  by_cases k : b = a
  · subst k
    rw [Function.update_self,low,ite_eq_left h,Function.update_self]
  rw [Function.update_of_ne k,low,low,Function.update_of_ne k]

theorem low_above {n : ℕ} (x : Axis → ℕ) {a : Axis} (h : n < a.val) (t : ℕ) :
    low n (Function.update x a t) = low n x := by
  funext b
  rw [low,low]
  split_ifs with k
  · rw [Function.update_of_ne fun e => by subst e; omega]
  rfl

theorem low_full (x : Axis → ℕ) : low (Extra.D+2) x = x :=
  funext fun a => ite_eq_left (by have := a.isLt; omega)

/-- The standard route to the site x along the axes 1, …, n. -/
def rods : ℕ → (Axis → ℕ) → List Step
  | 0, _ => []
  | n+1, x => rods n x ++ lift (ax (n+1)) (pos (low n x)) (x (ax (n+1)))

theorem rods_above {n : ℕ} (x : Axis → ℕ) {a : Axis} (h : n < a.val) (t : ℕ) :
    rods n (Function.update x a t) = rods n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have k : ax (n+1) ≠ a := fun e => by
      rw [← e,ax_val (by have := a.isLt; omega)] at h
      omega
    rw [rods,rods,ih (by omega),low_above x (by omega),Function.update_of_ne k]

theorem rods_route {n : ℕ} (h : n < Extra.D + 3) (x : Axis → ℕ) :
    Route (pos (low 0 x)) (rods n x) (pos (low n x)) := by
  induction n with
  | zero => exact Route.nil _
  | succ n ih =>
    refine (ih (by omega)).append ?_
    have r := lift_route (ax (n+1)) (pos (low n x)) (x (ax (n+1)))
    rwa [pos_up _ _ (by rw [low_next h,zero_add]),← low_succ h] at r

/-- The links of the standard route. -/
theorem mem_rods {n : ℕ} (h : n < Extra.D + 3) {x : Axis → ℕ} {e : Cell}
    (he : e ∈ (rods n x).map Prod.fst) : 1 ≤ e.2.val ∧ x e.2 ≠ 0 ∧ e.1 0 = x 0 ∧
      (x 1 = 0 → e.1 1 = 0) := by
  induction n with
  | zero => simp [rods] at he
  | succ n ih =>
    rw [rods,List.map_append,List.mem_append] at he
    rcases he with q | q
    · exact ih (by omega) q
    obtain ⟨i,hi,k⟩ := mem_lift q
    have v := ax_val h
    have k2 : e.2 = ax (n+1) := congrArg Prod.snd k
    have k1 (b : Axis) (hb : b ≠ ax (n+1)) : e.1 b = low n x b := by
      rw [k]
      change (pos (low n x) + i • unit (ax (n+1))) b = _
      rw [Pi.add_apply,WilsonStaircase.unit_steps,ite_eq_right hb,add_zero,pos]
    refine ⟨by rw [k2,v]; omega,by rw [k2]; omega,?_,fun x1 => ?_⟩
    · rw [k1 0 fun e => by rw [← e] at v; exact absurd v (by simp),low,
        ite_eq_left (show (0 : Axis).val ≤ n from Nat.zero_le _)]
    have k3 : (1 : Axis) ≠ ax (n+1) := fun e => by rw [← e,x1] at hi; omega
    rw [k1 1 k3,low]
    split_ifs
    · rw [x1]; rfl
    rfl

end

/-! ## One rectangle -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

variable (R P) in
/-- The distance for a square with sides of length r. -/
def width (r : ℕ) : ℝ := √(2*Fintype.card N) * √(lack R P r r)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace
  G] in
theorem width_nonneg (r : ℕ) : 0 ≤ width R P r := by unfold width; positivity

/-- Two legs along different axes in both orders. -/
theorem square_far (h : Limit R ν β P) (hb : 0 ≤ β) {a c : Axis} (n : a ≠ c) (u : Axis → ℕ)
    {s t r : ℕ} (hs : s ≤ r) (ht : t ≤ r) (hu : u a ≤ r) :
    far R P (fun z => path c (pos u) s z * hol (leg (Function.update u c (u c + s)) a t) z)
      (fun z => hol (leg u a t) z * path c (pos (Function.update u a t)) s z) ≤ width R P r := by
  have sh : pos (Function.update u c (u c + s)) = pos u + s • unit c := (pos_up u c rfl).symm
  by_cases q : u a ≤ t
  · have st : pos (Function.update u a t) = pos u + (t - u a) • unit a :=
      (pos_up u a (Nat.add_sub_cancel' q)).symm
    refine (far_loop h (a := c) (j := a) n (pos u) (t - u a) s fun x => ⟨1,?_⟩).trans_le
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (lack_mono h hb (by omega) hs))
        (Real.sqrt_nonneg _))
    rw [hol_leg,hol_leg,Function.update_of_ne n,ite_eq_left q,ite_eq_left q,sh,st,loop]
    group
  obtain ⟨v,hv⟩ : ∃ v, v = pos (Function.update u a t) := ⟨_,rfl⟩
  have sv : pos u = v + (u a - t) • unit a := by
    rw [hv,pos_up (t := u a) _ a (by rw [Function.update_self]; omega),Function.update_idem,
      Function.update_eq_self]
  have sw : pos (Function.update (Function.update u c (u c + s)) a t) = v + s • unit c := by
    rw [Function.update_comm n.symm,hv]
    exact (pos_up _ c (by rw [Function.update_of_ne n.symm])).symm
  refine (far_loop h (a := a) (j := c) n.symm v s (u a - t) fun x =>
    ⟨(path a v (u a - t) x)⁻¹,?_⟩).trans_le (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (lack_mono h hb hs (by omega))) (Real.sqrt_nonneg _))
  rw [hol_leg,hol_leg,Function.update_of_ne n,ite_eq_right q,ite_eq_right q,sw,loop,sv,← hv]
  group

/-! ## The standard route and one more leg -/

theorem rods_far (h : Limit R ν β P) (hb : 0 ≤ β) {r n : ℕ} (hn : n < Extra.D + 3)
    {x : Axis → ℕ} (hx : ∀ a, x a ≤ r) {a : Axis} (a1 : 1 ≤ a.val) (an : a.val ≤ n) {t : ℕ}
    (ht : t ≤ r) : far R P (fun z => hol (rods n x) z * hol (leg (low n x) a t) z)
      (hol (rods n (Function.update x a t))) ≤ (n - a.val : ℕ) * width R P r := by
  have := h.prob
  induction n with
  | zero => omega
  | succ n ih =>
    let c := ax (n+1)
    have hc : c.val = n+1 := ax_val hn
    have cr (l : List Step) : Continuous (hol (G := G) l) := hol_cont l
    have cp (b : Axis) (v : Axis → ℤ) (m : ℕ) : Continuous (path (G := G) b v m) := path_cont b v m
    have l0 := low_next hn x
    by_cases k : a = c
    · subst k
      have e : (fun z => hol (rods (n+1) x) z * hol (leg (low (n+1) x) c t) z) =
          hol (G := G) (rods (n+1) (Function.update x c t)) := by
        funext z
        rw [rods,rods,hol_append,hol_append,hol_lift,hol_lift,low_succ hn,mul_assoc,
          path_leg l0,rods_above x (by omega),low_above x (by omega),Function.update_self]
      rw [e,far_same]
      exact mul_nonneg (Nat.cast_nonneg _) (width_nonneg r)
    have an' : a.val ≤ n := by
      have : a.val ≠ n+1 := fun e => k (Fin.ext (e.trans hc.symm))
      omega
    let u := low n x
    let p := path (G := G) c (pos u) (x c)
    let p' := path (G := G) c (pos (Function.update u a t)) (x c)
    have e1 : (fun z => hol (rods (n+1) x) z * hol (leg (low (n+1) x) a t) z) = fun z : Cell → G =>
        hol (rods n x) z * (p z * hol (leg (Function.update u c (u c + x c)) a t) z) := by
      funext z
      rw [rods,hol_append,hol_lift,low_succ hn,mul_assoc,show u c = 0 from l0,zero_add]
    have e2 : hol (G := G) (rods (n+1) (Function.update x a t)) = fun z : Cell → G =>
        hol (rods n (Function.update x a t)) z * p' z := by
      funext z
      rw [rods,hol_append,hol_lift,low_update x an',Function.update_of_ne (Ne.symm k)]
    have ux : u a ≤ r := by
      change (if a.val ≤ n then x a else 0) ≤ r
      rw [ite_eq_left an']
      exact hx a
    have s1 := square_far h hb k u (hx c) ht ux
    have s2 := ih (by omega) an'
    have g1 := far_mul (R := R) (P := P) (cr (rods n x)) ((cp c (pos u) (x c)).mul
      (cr (leg (Function.update u c (u c + x c)) a t))) (cr (rods n x))
      ((cr (leg u a t)).mul (cp c (pos (Function.update u a t)) (x c)))
    have g2 := far_mul (R := R) (P := P) ((cr (rods n x)).mul (cr (leg u a t)))
      (cp c (pos (Function.update u a t)) (x c)) (cr (rods n (Function.update x a t)))
      (cp c (pos (Function.update u a t)) (x c))
    rw [far_same,zero_add] at g1
    rw [far_same,add_zero] at g2
    have e3 : (fun z : Cell → G => hol (rods n x) z * (hol (leg u a t) z * p' z)) =
        fun z => hol (rods n x) z * hol (leg u a t) z * p' z := funext fun z => (mul_assoc _ _ _).symm
    rw [e1,e2]
    refine (far_tri ((cr _).mul ((cp _ _ _).mul (cr _)))
      ((cr (rods n x)).mul ((cr (leg u a t)).mul (cp c (pos (Function.update u a t)) (x c))))
      ((cr _).mul (cp _ _ _))).trans ?_
    have g3 : far R P (fun z => hol (rods n x) z * (hol (leg u a t) z * p' z))
        (fun z => hol (rods n (Function.update x a t)) z * p' z) ≤
          (n - a.val : ℕ) * width R P r := by
      rw [e3]
      exact g2.trans s2
    have c1 : ((n + 1 - a.val : ℕ) : ℝ) = (n - a.val : ℕ) + 1 := by
      rw [Nat.sub_add_comm an',Nat.cast_add_one]
    rw [c1,add_mul,one_mul,add_comm]
    exact add_le_add g3 (g1.trans s1)

/-! ## Several legs -/

variable (R P) in
/-- The route l from x to y is close to the difference of the standard routes. -/
def Near (l : List Step) (x y : Axis → ℕ) (d : ℝ) : Prop :=
  far R P (fun z => hol (rods (Extra.D+2) x) z * hol l z) (hol (rods (Extra.D+2) y)) ≤ d

theorem Near.leg (h : Limit R ν β P) (hb : 0 ≤ β) {r : ℕ} {x : Axis → ℕ} (hx : ∀ a, x a ≤ r)
    {a : Axis} (a1 : 1 ≤ a.val) {t : ℕ} (ht : t ≤ r) :
    Near R P (leg x a t) x (Function.update x a t) ((Extra.D + 2 - a.val : ℕ) * width R P r) := by
  have k := rods_far h hb (n := Extra.D+2) (by omega) hx a1 (by have := a.isLt; omega) ht
  rwa [low_full] at k

omit [T2Space G] [Nonempty N] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem Near.append (h : Limit R ν β P) {l m : List Step} {x y z : Axis → ℕ} {d e : ℝ}
    (a : Near R P l x y d) (b : Near R P m y z e) : Near R P (l ++ m) x z (d + e) := by
  have := h.prob
  have cr (l : List Step) : Continuous (hol (G := G) l) := hol_cont l
  have g := far_mul (R := R) (P := P) ((cr (rods (Extra.D+2) x)).mul (cr l)) (cr m)
    (cr (rods (Extra.D+2) y)) (cr m)
  rw [far_same,add_zero] at g
  have e1 : (fun v : Cell → G => hol (rods (Extra.D+2) x) v * hol (l ++ m) v) =
      fun v => hol (rods (Extra.D+2) x) v * hol l v * hol m v :=
    funext fun v => by rw [hol_append,mul_assoc]
  unfold Near
  rw [e1]
  exact (far_tri (((cr _).mul (cr _)).mul (cr _)) ((cr (rods (Extra.D+2) y)).mul (cr m))
    (cr _)).trans (add_le_add (g.trans a) b)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace
  G] [Nonempty N] in
theorem Near.nil (x : Axis → ℕ) : Near R P [] x x 0 := by
  have e : (fun z : Cell → G => hol (rods (Extra.D+2) x) z * hol [] z) =
      hol (rods (Extra.D+2) x) := funext fun z => by rw [hol,mul_one]
  unfold Near
  rw [e,far_same]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- The standard route to a site at the distance r along the axis 1. -/
theorem rods_ahead {x : Axis → ℕ} (x1 : x 1 = 0) (r n : ℕ) (hn : n + 1 < Extra.D + 3)
    (z : Cell → G) : hol (rods (n+1) (Function.update x 1 r)) z =
      path 1 (pos (low 0 x)) r z * hol (rods (n+1) x) (shift (ahead r) z) := by
  have v1 : (1 : Axis).val = 1 := ax_val (i := 1) (by omega)
  induction n with
  | zero =>
    rw [rods,rods,rods,rods,List.nil_append,List.nil_append,hol_lift,hol_lift,zero_add,ax_one,
      low_above x (by omega),Function.update_self,x1,path,mul_one]
  | succ n ih =>
    have k : ax (n+1+1) ≠ 1 := fun e => by
      have := congrArg Fin.val e
      rw [ax_val hn,v1] at this
      omega
    have u : pos (Function.update (low (n+1) x) 1 r) = pos (low (n+1) x) + ahead r :=
      (pos_up _ _ (by rw [low]; split_ifs <;> omega)).symm
    have e (y : Axis → ℕ) : rods (n+1+1) y =
        rods (n+1) y ++ lift (ax (n+1+1)) (pos (low (n+1) y)) (y (ax (n+1+1))) := rfl
    rw [e,e,hol_append,hol_append,hol_lift,hol_lift,ih (by omega),
      low_update x (by omega),Function.update_of_ne k,path_shift,u,mul_assoc]

end

end
end Theory.WilsonLoom
