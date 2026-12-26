import CheckForm

/-!
# Bounds for separated fields on opposite sides of a time plane
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Reflected
open Wilson Wilson.ObservablePhases Function
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g}
  {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonTime

variable {c h : ℝ} {u w : Raw C} {v : List C.Token}

def Behind (h : ℝ) (w : Raw C) := ∀ z ∈ w, time z.1 ≤ h

def Ahead (h : ℝ) (w : Raw C) := ∀ z ∈ w, h ≤ time z.1

structure Placed (c : ℝ) (v : List C.Token) (w : Raw C) : Prop where
  labels : w.map Prod.snd = v
  spread : Spread c w

theorem time_norm (x : Spacetime) : |time x| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x timeAxis

theorem time_difference (x y : Spacetime) : time x - time y ≤ ‖x-y‖ :=
  (le_abs_self _).trans (time_norm (x-y))

theorem time_add (x y : Spacetime) : time (x+y) = time x + time y := rfl

theorem time_sub (x y : Spacetime) : time (x-y) = time x - time y := rfl

theorem flip_dist (x y : Spacetime) : ‖flip x - flip y‖ = ‖x-y‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases a : i = timeAxis
  · simp only [PiLp.sub_apply,flip,ite_eq_left a,neg_sub_neg,norm_sub_rev]
  · simp only [PiLp.sub_apply,flip,ite_eq_right a]

theorem Spread.moved (a : Spread c w) (x : Spacetime) : Spread c (move x w) := by
  rw [Spread,move,List.pairwise_map]
  simpa only [Spread,add_sub_add_right_eq_sub] using a

theorem Placed.moved (a : Placed c v w) (x : Spacetime) : Placed c v (move x w) := by
  refine ⟨?_,a.spread.moved x⟩
  simpa only [move,List.map_map,comp_def] using a.labels

theorem Placed.shifted (a : Placed c v w) (t : ℝ) : Placed c v (shift t w) :=
  a.moved _

theorem Spread.mirror (a : Spread c w) (D : WilsonData B C) :
    Spread c (reflected D w) := by
  let r : Spacetime × C.Token → Spacetime × C.Token := fun z => (flip z.1,D.starToken z.2)
  change Spread c (w.reverse.map r)
  rw [Spread,List.pairwise_map,List.pairwise_reverse]
  exact List.Pairwise.imp (fun {_ _} e => by dsimp only [r]; rw [flip_dist,norm_sub_rev]; exact e) a

theorem Placed.mirror (a : Placed c v w) (D : WilsonData B C) :
    Placed c (v.reverse.map D.starToken) (reflected D w) := by
  refine ⟨?_,a.spread.mirror D⟩
  simp only [← a.labels,reflected,List.map_map,List.map_reverse,comp_def]

theorem Placed.append {v' : List C.Token} (a : Placed c v u) (b : Placed c v' w)
    (d : ∀ x ∈ u, ∀ y ∈ w, c ≤ ‖x.1 - y.1‖) :
    Placed c (v++v') (u++w) := by
  refine ⟨by rw [List.map_append,a.labels,b.labels],List.pairwise_append.mpr ⟨a.spread,b.spread,d⟩⟩

theorem Placed.sides {v' : List C.Token} (a : Placed c v u) (b : Placed c v' w)
    (j : Behind h u) (k : Ahead (h+c) w) : Placed c (v++v') (u++w) := by
  apply a.append b
  intro x hx y hy
  rw [norm_sub_rev]
  exact le_trans (by linarith [j x hx,k y hy]) (time_difference y.1 x.1)


theorem Ahead.future (a : Ahead c w) (b : Spread c w) (hc : 0 < c) : w ∈ Future C := by
  refine ⟨b.good hc,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact hc.trans_le (a z hz)

theorem Behind.mirror (a : Behind h w) (D : WilsonData B C) :
    Ahead (-h) (reflected D w) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact (neg_le_neg (a x (List.mem_reverse.mp hx))).trans_eq (flip_time _).symm

theorem Ahead.mirror (a : Ahead h w) (D : WilsonData B C) :
    Behind (-h) (reflected D w) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact (flip_time _).trans_le (neg_le_neg (a x (List.mem_reverse.mp hx)))

theorem Ahead.shifted (a : Ahead h w) (t : ℝ) : Ahead (h+t) (shift t w) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact (add_le_add_left (a x hx) _).trans_eq (shift_time t _).symm

theorem Behind.shifted (a : Behind h w) (t : ℝ) : Behind (h+t) (shift t w) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact (shift_time t _).trans_le (add_le_add_left (a x hx) _)

theorem Ahead.mono {k : ℝ} (a : Ahead h w) (d : k ≤ h) : Ahead k w :=
  fun z hz => d.trans (a z hz)

theorem Behind.mono {k : ℝ} (a : Behind h w) (d : h ≤ k) : Behind k w :=
  fun z hz => (a z hz).trans d

theorem placed_one (c : ℝ) (x : Spacetime) (q : C.Token) : Placed c [q] [(x,q)] :=
  ⟨rfl,List.pairwise_singleton _ _⟩

def atPoint (T : Hierarchy C) (q : C.Token) (w : Raw C) (x : Spacetime) : ℝ :=
  (read T none ((x,q)::w)).re



theorem Behind.exists_plane (w : Raw C) : ∃ h, Behind h w := by
  obtain ⟨h,b⟩ := ((List.finite_toSet w).image (fun z => time z.1)).bddAbove
  exact ⟨h,fun z hz => b (mem_image_of_mem _ hz)⟩

theorem Behind.clear (i : Behind h w) (a : Good w) {x : Spacetime}
    (k : h < time x) (q : C.Token) : Good ((x,q)::w) := by
  refine List.nodup_cons.mpr ⟨?_,a⟩
  intro b
  obtain ⟨z,hz,e⟩ := List.mem_map.mp b
  change z.1 = x at e
  exact k.not_ge (e ▸ i z hz)


namespace EuclideanData
open WilsonHankel WilsonForms WilsonForms.Combo Mirror

attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable (E : EuclideanData T)


theorem front_bound (c : ℝ) (hc : 0 < c) (v : List C.Token) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y : Front C, Placed c v x.val → Placed c v y.val →
        Ahead c x.val → Ahead c y.val → |E.base x y| ≤ M := by
  obtain ⟨M,hm,k⟩ := E.word_bound c hc (v.reverse.map E.lattice.starToken ++ v)
  refine ⟨M,hm,?_⟩
  intro x y a b i j
  have h := (a.mirror E.lattice).sides b (i.mirror E.lattice) (j.mono (by linarith))
  exact (Complex.abs_re_le_norm _).trans (k _ h.labels h.spread)

theorem reflected_front (hc : 0 < c) (a : Spread c w) (i : Behind (-c) w) :
    reflected E.lattice w ∈ Future C :=
  ((i.mirror E.lattice).mono (neg_neg c).symm.le).future (a.mirror E.lattice) hc

def back (hc : 0 < c) (a : Spread c w) (i : Behind (-c) w) : Front C :=
  ⟨_,E.reflected_front hc a i⟩

theorem back_bound (c : ℝ) (hc : 0 < c) (v : List C.Token) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y : Raw C, ∀ a : Placed c v x, ∀ b : Placed c v y,
      ∀ i : Behind (-c) x, ∀ j : Behind (-c) y,
        |E.base (E.back hc a.spread i) (E.back hc b.spread j)| ≤ M := by
  obtain ⟨M,hm,k⟩ := E.front_bound c hc (v.reverse.map E.lattice.starToken)
  refine ⟨M,hm,?_⟩
  intro x y a b i j
  exact k _ _ (a.mirror E.lattice) (b.mirror E.lattice)
    ((i.mirror E.lattice).mono (neg_neg c).symm.le)
    ((j.mirror E.lattice).mono (neg_neg c).symm.le)

def single (q : C.Token) {x : Spacetime} (h : 0 < time x) : Front C :=
  ⟨[(x,q)],by simp [Future,Good,h]⟩

theorem point_base (q : C.Token) (hc : 0 < c) (a : Spread c w) (i : Behind (-c) w)
    {x : Spacetime} (hx : 0 < time x) :
    E.base (E.back hc a i) (single q hx) = atPoint T q w x := by
  have b := disjoint_halves E.lattice (E.back hc a i).property (single q hx).property
  change Good (reflected E.lattice (reflected E.lattice w) ++ [(x,q)]) at b
  rw [reflected_twice] at b
  change (read T none (reflected E.lattice (reflected E.lattice w) ++ [(x,q)])).re = _
  rw [reflected_twice,E.perm_read b List.perm_append_comm]
  rfl



theorem point_square (q : C.Token) (hc : 0 < c) (a : Spread c w) (i : Behind (-c) w)
    {x y : Spacetime} (hx : 0 < time x) (hy : 0 < time y) :
    (atPoint T q w x - atPoint T q w y)^2 ≤
      E.base (E.back hc a i) (E.back hc a i) *
        (E.base (single q hx) (single q hx) - 2*E.base (single q hx) (single q hy) +
         E.base (single q hy) (single q hy)) := by
  have u := pair_bound E.base E.base_symm E.base_pos (atom (E.back hc a i))
    (sub (atom (single q hx)) 1 (atom (single q hy)))
  simp only [left,right,atom_pair,point_base,one_mul] at u
  rw [E.base_symm (single q hy) (single q hx)] at u
  linarith only [u]

def axisPair (q : C.Token) (s : ℝ) : ℝ :=
  (read T none [(0,E.lattice.starToken q),(along s,q)]).re

theorem along_time (s : ℝ) : time (along s) = s := by
  simpa [time] using shift_time s 0

theorem flip_diff (x : Spacetime) : x - flip x = along (2*time x) := by
  ext i
  by_cases k : i = timeAxis
  · subst i
    simp [flip,timeAxis,along,two_mul,time]
  simp [timeAxis] at k
  simp [flip,along,timeAxis,k]

theorem single_pair (q : C.Token) {x : Spacetime} (hx : 0 < time x) (s : ℝ)
    (hy : 0 < time (x+along s)) :
    E.base (single q hx) (single q hy) = E.axisPair q (2*time x + s) := by
  have h := disjoint_halves E.lattice (single q hx).property (single q hy).property
  change Good [(flip x,E.lattice.starToken q),(x+along s,q)] at h
  have j : x + along s + -flip x = along (2*time x + s) := by
    rw [← along_sum,← flip_diff,sub_eq_add_neg,add_right_comm]
  change (read T none [(flip x,E.lattice.starToken q),(x+along s,q)]).re = _
  rw [← stationary E.lattice E.readings _ h (-flip x)]
  simp only [move,List.map_cons,List.map_nil,add_neg_cancel,j,axisPair]

theorem single_self (q : C.Token) {x : Spacetime} (hx : 0 < time x) :
    E.base (single q hx) (single q hx) = E.axisPair q (2*time x) := by
  have z : along 0 = 0 := by ext i; simp [along]
  have j := E.single_pair q hx 0 (by rwa [z,add_zero])
  simpa only [z,add_zero] using j



theorem axis_nonneg (q : C.Token) {s : ℝ} (hs : 0 < s) : 0 ≤ E.axisPair q s := by
  have a : 0 < time (along (s/2)) := by rw [along_time]; positivity
  have b := E.base_pos (atom (single q a))
  rwa [atom_pair,E.single_self,along_time,mul_div_cancel₀ _ (two_ne_zero' ℝ)] at b

theorem axis_anti (q : C.Token) : AntitoneOn (E.axisPair q) (Ioi 0) := by
  intro r hr t _ ht
  have a : 0 < time (along (r/2)) := by rw [along_time]; exact half_pos hr
  have b : 0 ≤ (t-r)/2 := div_nonneg (sub_nonneg.mpr ht) (by norm_num)
  have d : 0 < time (along (r/2) + along ((t-r)/2)) := by
    rw [shift_time]
    exact add_pos_of_pos_of_nonneg a b
  have u : travel ((t-r)/2) (single q a) = single q d := by
    ext1
    rw [travel_val b]
    rfl
  have e := E.travel_bound b (single q a)
  rwa [u,E.single_self,E.single_self,shift_time,along_time,
    show 2*(r/2 + (t-r)/2) = t by ring,show 2*(r/2) = r by ring] at e

theorem point_change (q : C.Token) (hc : 0 < c) (a : Spread c w) (i : Behind (-c) w)
    {x : Spacetime} (hx : 0 < time x) {s : ℝ} (hs : 0 ≤ s) {M : ℝ}
    (m : |E.base (E.back hc a i) (E.back hc a i)| ≤ M) :
    (atPoint T q w x - atPoint T q w (x + along s))^2 ≤
      M * (E.axisPair q (2*time x) - E.axisPair q (2*time x + s)) := by
  have hy : 0 < time (x + along s) := by rw [shift_time]; exact add_pos_of_pos_of_nonneg hx hs
  have d := E.point_square q hc a i hx hy
  rw [E.single_self,E.single_pair,E.single_self,shift_time] at d
  have p := E.base_pos (atom (E.back hc a i))
  rw [atom_pair] at p
  have k := E.axis_anti q (mem_Ioi.mpr (by positivity : 0 < 2*time x + s))
    (mem_Ioi.mpr (by positivity : 0 < 2*(time x + s))) (by linarith)
  apply d.trans
  apply le_trans (mul_le_mul_of_nonneg_left (show
    _ ≤ E.axisPair q (2*time x) - E.axisPair q (2*time x + s) by linarith only [k]) p)
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans m)
    (sub_nonneg.mpr (E.axis_anti q (mem_Ioi.mpr (by positivity))
      (mem_Ioi.mpr (by positivity)) (by linarith)))



/-- The large-time limit is allowed to contain contributions of
different vacuum sectors. -/
theorem axis_limit (q : C.Token) : ∃ b, Tendsto (E.axisPair q) atTop (𝓝 b) := by
  let f (r : ℝ) := E.axisPair q (max r 1)
  have h (r : ℝ) : 0 < max r 1 := zero_lt_one.trans_le (le_max_right _ _)
  have a : Antitone f := fun r t l =>
    E.axis_anti q (h r) (h t) (max_le_max l le_rfl)
  have b : BddBelow (range f) := ⟨0,by
    rintro _ ⟨r,rfl⟩
    exact E.axis_nonneg q (h r)⟩
  refine ⟨_,(tendsto_atTop_ciInf a b).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  exact congrArg (E.axisPair q) (max_eq_left hr)

include E in
theorem point_late (q : C.Token) (hc : 0 < c) (a : Spread c w) (i : Behind (-c) w)
    {x : ℝ → Spacetime} (hx : Tendsto (fun r => time (x r)) atTop atTop)
    {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun r => atPoint T q w (x r) - atPoint T q w (x r + along s)) atTop (𝓝 0) := by
  let M := |E.base (E.back hc a i) (E.back hc a i)|
  obtain ⟨b,d⟩ := E.axis_limit q
  have j := hx.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have k := (tendsto_const_nhds (x:=M)).mul
    ((d.comp j).sub (d.comp (tendsto_atTop_add_const_right _ s j)))
  simp only [comp_def,sub_self,mul_zero] at k
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [hx.eventually (eventually_gt_atTop 0),
    k.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with r hr u
  rw [Real.dist_eq,sub_zero]
  have h := (E.point_change q hc a i hr hs le_rfl).trans_lt u
  exact lt_of_pow_lt_pow_left₀ 2 e.le (by rwa [sq_abs])



include E

theorem point_shift (q : C.Token) {x : Spacetime} (a : Good ((x,q)::w)) (d : ℝ) :
    atPoint T q (shift d w) (x + along d) = atPoint T q w x :=
  congrArg Complex.re (stationary_time E.lattice E.readings a d)

theorem late (q : C.Token) (hc : 0 < c) (a : Spread c w)
    {x : ℝ → Spacetime} (hx : Tendsto (fun r => time (x r)) atTop atTop)
    {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun r => atPoint T q w (x r) - atPoint T q w (x r + along s)) atTop (𝓝 0) := by
  obtain ⟨h,i⟩ := Behind.exists_plane w
  let d := -c-h
  have j : Behind (-c) (shift d w) := (i.shifted d).mono (by dsimp [d]; linarith)
  have k : Tendsto (fun r => time (x r + along d)) atTop atTop := by
    simp only [shift_time]
    exact tendsto_atTop_add_const_right _ d hx
  refine (E.point_late q hc (show Spread c (shift d w) from a.moved (along d)) j k hs).congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop h)] with r hr
  have e := i.clear (a.good hc) hr q
  have u := i.clear (a.good hc) (show h < time (x r + along s) by rw [shift_time]; linarith) q
  rw [add_right_comm (x r),E.point_shift _ e,E.point_shift _ u]

/-- A temporal two-point tail estimate. It bounds a decrease between
two positive separations and does not specify the limiting constant. -/
def Fast (α : ℝ) (q : C.Token) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ t s, 1 ≤ t → 0 ≤ s →
    E.axisPair q (2*t) - E.axisPair q (2*t+s) ≤ (A * Real.exp (-α*t))^2

theorem parallel_bound {α : ℝ} {q : C.Token} (f : E.Fast α q)
    (hc : 0 < c) (v : List C.Token) :
    ∃ K : ℝ, 0 < K ∧ ∀ w, Placed c v w → Behind (-c) w →
    ∀ x : Spacetime, 1 ≤ time x → ∀ s, 0 ≤ s →
      |atPoint T q w x - atPoint T q w (x + along s)| ≤ K * Real.exp (-α*time x) := by
  obtain ⟨M,m,b⟩ := E.back_bound c hc v
  obtain ⟨A,e,u⟩ := f
  refine ⟨Real.sqrt M * A,by positivity,?_⟩
  intro w a i x h s hs
  have d := E.point_change q hc a.spread i (zero_lt_one.trans_le h) hs (b w w a a i i)
  have k := d.trans (mul_le_mul_of_nonneg_left (u (time x) s h hs) m.le)
  apply le_of_sq_le_sq _ (by positivity)
  rwa [sq_abs,mul_assoc,mul_pow,Real.sq_sqrt m.le]


end EuclideanData

end Reflected


end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.axis_limit
#print axioms WilsonPublicCheck.Reflected.EuclideanData.late
#print axioms WilsonPublicCheck.Reflected.EuclideanData.point_change
#print axioms WilsonPublicCheck.Reflected.EuclideanData.parallel_bound
