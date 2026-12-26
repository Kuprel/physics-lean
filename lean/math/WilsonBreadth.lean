import math.WilsonBox
import math.WilsonTour

/-!
# The string tension and the width of a box

Let n = w^(d-2) be the number of sites of a cross section of width w. If the loss of the square loop
with sides w+1 is below a small constant, which depends only on the dimension d, then

  σ ≤ 10 d' (N²/β) / n,  d' = d - 1

in every infinite-volume limit (`Limit.tension_width`). So a string which can spread over the whole
cross section has a much smaller tension than a straight string.

The routes of the box are close to the straight route (`thread_near`), so the trial state satisfies
the assumption of `Loom.tension_le`.
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud Theory.WilsonFrames
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep Theory.WilsonTension
open Theory.WilsonStrongCoupling Theory.WilsonCharge Theory.WilsonFar
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {w : ℕ}

/-! ## The masts -/

/-- The standard route from the origin to a site of the cross section. -/
def mast (h : Deck w) : List Step := rods (Extra.D+2) (put 0 h)

theorem low_base (t : ℕ) (h : Deck w) : pos (low 0 (put t h)) = 0 := by
  funext a
  rw [pos,low]
  split_ifs with k
  · have : a = 0 := Fin.ext (Nat.le_zero.mp k)
    subst this
    rw [put_zero]
    rfl
  rfl

theorem mast_route (h : Deck w) : Route 0 (mast h) (pos (put 0 h)) := by
  have r := rods_route (n := Extra.D+2) (by omega) (put 0 h)
  rwa [low_base,low_full] at r

theorem mast_upright : Upright (mast (w := w)) := fun h a ha => by
  obtain ⟨p,q,s,t⟩ := mem_rods (by omega) (List.mem_map_of_mem ha)
  refine ⟨by rw [s,put_zero]; rfl,fun e => ?_,fun e => ?_,t (put_one 0 h)⟩
  · rw [e] at p
    exact absurd p (by simp)
  rw [e,put_one] at q
  exact q rfl

/-! ## The routes are close to the straight route -/

/-- The number of rectangles between a route and the straight route. -/
def rects : ℕ := 2 * (Extra.D+1) + ∑ j ∈ Finset.range (Extra.D+1), (Extra.D - j)

theorem cross_near (l : Limit R ν β P) (hβ : 0 ≤ β) {s : ℕ} (hs : s ≤ w+1) (h k : Deck w) {j : ℕ}
    (hj : j ≤ Extra.D+1) : Near R P (cross s h k j) (put s h) (put s (mix j h k))
      ((∑ i ∈ Finset.range j, (Extra.D - i) : ℕ) * width R P (w+1)) := by
  induction j with
  | zero =>
    rw [mix_zero,Finset.sum_range_zero,Nat.cast_zero,zero_mul]
    exact Near.nil _
  | succ j ih =>
    have a := Near.leg l hβ (put_le hs (Nat.le_succ w) (mix j h k)) (a := ax (j+2))
      (by rw [ax_deck ⟨j,by omega⟩]; exact Nat.le_add_left 1 _)
      (put_le hs (Nat.le_succ w) k (ax (j+2)))
    rw [mix_next s (by omega),ax_deck ⟨j,by omega⟩] at a
    have b := (ih (by omega)).append l a
    rw [Finset.sum_range_succ,Nat.cast_add,add_mul]
    have e : Extra.D + 2 - ((⟨j,by omega⟩ : Fin (Extra.D+1)).val + 2) = Extra.D - j := by
      dsimp only
      omega
    rwa [e] at b

theorem thread_near (l : Limit R ν β P) (hβ : 0 ≤ β) (h k : Deck w) (s : Fin w) :
    Near R P (thread h k s) (put 0 h) (put (w+1) k) ((rects : ℕ) * width R P (w+1)) := by
  have hs : s.val+1 ≤ w+1 := by omega
  have a := Near.leg l hβ (put_le (Nat.zero_le _) (Nat.le_succ w) h) (a := 1) one_val.ge hs
  have b := cross_near l hβ hs h k le_rfl
  have c := Near.leg l hβ (put_le hs (Nat.le_succ w) k) (a := 1) one_val.ge (le_refl (w+1))
  rw [put_side,one_val] at a c
  rw [mix_full] at b
  have t := a.append l (b.append l c)
  have e : ((Extra.D + 2 - 1 : ℕ) : ℝ) * width R P (w+1) +
      ((∑ i ∈ Finset.range (Extra.D+1), (Extra.D - i) : ℕ) * width R P (w+1) +
        ((Extra.D + 2 - 1 : ℕ) : ℝ) * width R P (w+1)) = (rects : ℕ) * width R P (w+1) := by
    rw [rects,show Extra.D + 2 - 1 = Extra.D + 1 from rfl]
    push_cast
    ring
  rwa [e] at t

theorem tour_straight (l : Limit R ν β P) (hβ : 0 ≤ β) (h k : Deck w) (s : Fin w) :
    far R P ((box G w).tour mast h k (s,false)) (path 1 0 (w+1)) ≤
      (rects : ℕ) * width R P (w+1) := by
  have := l.prob
  have cr (l : List Step) : Continuous (hol (G := G) l) := hol_cont l
  have cp : Continuous (path (G := G) 1 0 (w+1)) := path_cont _ _ _
  have cs := shift_cont (G := G) (ahead (w+1))
  have n := thread_near l hβ h k s
  unfold Near at n
  have e : hol (G := G) (rods (Extra.D+2) (put (w+1) k)) =
      fun z => path 1 0 (w+1) z * hol (mast k) (shift (ahead (w+1)) z) := funext fun z => by
    have a := rods_ahead (put_one 0 k) (w+1) (Extra.D+1) (by omega) z
    rwa [put_side,low_base] at a
  rw [e] at n
  have g := far_mul (R := R) (P := P) ((cr (rods (Extra.D+2) (put 0 h))).mul (cr (thread h k s)))
    ((cr (mast k)).comp cs).inv (cp.mul ((cr (mast k)).comp cs)) ((cr (mast k)).comp cs).inv
  have z : far R P (fun x => (hol (G := G) (mast k) (shift (ahead (w+1)) x))⁻¹)
      (fun x => (hol (mast k) (shift (ahead (w+1)) x))⁻¹) = 0 := far_same _
  have e2 : (fun x : Cell → G => path 1 0 (w+1) x * hol (mast k) (shift (ahead (w+1)) x) *
      (hol (mast k) (shift (ahead (w+1)) x))⁻¹) = path 1 0 (w+1) :=
    funext fun x => mul_inv_cancel_right _ _
  change far R P ((box G w).tour mast h k (s,false)) (fun x : Cell → G => path 1 0 (w+1) x *
    hol (mast k) (shift (ahead (w+1)) x) * (hol (mast k) (shift (ahead (w+1)) x))⁻¹) ≤
      far R P _ _ + far R P (fun x => (hol (G := G) (mast k) (shift (ahead (w+1)) x))⁻¹)
        (fun x => (hol (mast k) (shift (ahead (w+1)) x))⁻¹) at g
  rw [e2,z,add_zero] at g
  exact g.trans n

/-! ## The mirror images -/

/-- The reflection of a slab. -/
def swing (r : ℕ) (z : Cell → G) : Cell → G := reflectAlong 1 (shift (ahead r) z)

omit [Nonempty N] in
theorem swing_law (l : Limit R ν β P) (r : ℕ) : MeasurePreserving (swing (G := G) r) P P :=
  (l.along_law 1).comp (l.translate (ahead r))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem path_swing (r : ℕ) {n : ℕ} (hn : n ≤ r) (z : Cell → G) :
    path 1 0 n (swing r z) = (path 1 ((r-n) • unit 1) n z)⁻¹ := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    have e : swing r z (0 + n • unit 1,1) = (z ((r-(n+1)) • unit 1,1))⁻¹ := by
      change reflectAlong 1 (shift (ahead r) z) _ = _
      rw [mirror_apply,ite_eq_left rfl]
      refine congrArg (fun e => (z e)⁻¹) (?_ : flip r (0 + n • unit 1,1) = _)
      refine Prod.ext (funext fun b => ?_) rfl
      by_cases k : b = 1
      · subst k
        rw [flip_side,ite_eq_left rfl]
        simp only [zero_add,WilsonStaircase.unit_steps,ite_true]
        omega
      rw [flip_ne r _ k]
      simp only [zero_add,WilsonStaircase.unit_steps,ite_eq_right k]
    have a := path_add 1 ((r-(n+1)) • unit 1) 1 n z
    have q : ((r-(n+1)) • unit 1 + 1 • unit 1 : Axis → ℤ) = (r-n) • unit 1 := by
      rw [← add_smul]
      congr 1
      omega
    rw [path_one,q,add_comm 1 n] at a
    rw [path,ih (by omega),e,a,mul_inv_rev]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem tour_swing (h k : Deck w) (s : Fin w) (z : Cell → G) :
    (box G w).tour mast h k (s,true) z =
      ((box G w).tour mast k h (s,false) (swing (w+1) z))⁻¹ := by
  have : Nonempty (Deck w) := ⟨h⟩
  have a : hol (mast h) (shift (ahead (w+1)) (swing (w+1) z)) = hol (mast h) z := by
    rw [swing,shift_mirror,mast_mirror mast_upright]
  have b : hol (mast k) (swing (w+1) z) = hol (mast k) (shift (ahead (w+1)) z) := by
    rw [swing,mast_mirror mast_upright]
  have c : hol (thread k h s) (swing (w+1) z) = (hol (turnback (w+1) (thread k h s)) z)⁻¹ :=
    hol_turnback _ _ _
  change hol (mast h) z * hol (turnback (w+1) (thread k h s)) z *
    (hol (mast k) (shift (ahead (w+1)) z))⁻¹ = (hol (mast k) (swing (w+1) z) *
      hol (thread k h s) (swing (w+1) z) *
        (hol (mast h) (shift (ahead (w+1)) (swing (w+1) z)))⁻¹)⁻¹
  rw [a,b,c]
  group

theorem tour_near (l : Limit R ν β P) (hβ : 0 ≤ β) (h k : Deck w) (ω : Fin w × Bool) :
    far R P ((box G w).tour mast h k ω) (path 1 0 (w+1)) ≤ (rects : ℕ) * width R P (w+1) := by
  obtain ⟨s,_ | _⟩ := ω
  · exact tour_straight l hβ h k s
  have := l.prob
  have : Nonempty (Deck w) := ⟨h⟩
  have : Nonempty (Fin w × Bool) := ⟨(s,true)⟩
  refine le_of_eq_of_le ?_ (tour_straight l hβ k h s)
  have cA := (box G w).tour_cont (mast := mast) k h (s,false)
  have cp : Continuous (path (G := G) 1 0 (w+1)) := path_cont _ _ _
  unfold far root
  congr 1
  rw [← mean_real (swing_law l (w+1)) (f := fun x => ‖R.ρ ((box G w).tour mast k h (s,false) x) -
    R.ρ (path 1 0 (w+1) x)‖^2) (((R.cont.comp cA).sub (R.cont.comp cp)).norm.pow 2)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have e := path_swing (w+1) le_rfl x
  rw [Nat.sub_self,zero_smul] at e
  rw [tour_swing,e,← norm_inv_sub R (_)⁻¹,inv_inv]

/-! ## The tension -/

omit [T2Space G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem width_sq (l : Limit R ν β P) (r : ℕ) :
    width R P r ^ 2 = 2 * Fintype.card N * lack R P r r := by
  have := l.prob
  have k : 0 ≤ lack R P r r := sub_nonneg.mpr (mean_le l r r)
  rw [width,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt k]

omit [Extra] in
theorem exp_small {x : ℝ} (h : x ≤ 1/125) : Real.exp x ≤ 5/4 := by
  have a := Real.add_one_le_exp (-x)
  have b := Real.exp_pos x
  have c : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  nlinarith only [a,b,c,h]

/-- **The string tension is at most the coupling divided by the number of sites of a cross section**,
as long as the square loops of the width of the cross section have a small loss. -/
theorem _root_.Theory.WilsonVacuum.Limit.tension_width (l : Limit R ν β P) (hβ : 0 < β)
    (hw : 1 ≤ w) (s : 250 * (Extra.D+2) * (w+1) * ((Fintype.card N : ℝ)^2/β) ≤ 1)
    (g : 4 * (2*(rects : ℕ)+1)^2 * lack R P (w+1) (w+1) ≤ 1) :
    tension R P ≤ 10 * (Extra.D+2) * ((Fintype.card N : ℝ)^2/β) / w^(Extra.D+1) := by
  have := l.prob
  have : Nonempty (Fin w) := ⟨⟨0,hw⟩⟩
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 < β / Fintype.card N := div_pos hβ n0
  obtain ⟨c,hc⟩ : ∃ c, c = (Fintype.card N : ℝ)^2/β := ⟨_,rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  rw [← hc] at s ⊢
  have xb : 2 * Fintype.card N/(β / Fintype.card N) = 2*c := by
    rw [hc]
    field_simp
  let L := (Extra.D+2) * (w+1)
  let κ := 2*c*L
  have κ0 : 0 ≤ κ := by positivity
  have κe : κ = 2*c*((Extra.D+2)*(w+1)) := by
    change 2*c*(((Extra.D+2) * (w+1) : ℕ) : ℝ) = _
    push_cast
    ring
  have κ1 : κ ≤ 1/125 := by rw [κe]; linarith only [s]
  have ex := exp_small κ1
  have m : (Fintype.card (Deck w) : ℝ) = (w:ℝ)^(Extra.D+1) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  have w1 : (1:ℝ) ≤ w := Nat.one_le_cast.mpr hw
  have m1 : 1 ≤ (w:ℝ)^(Extra.D+1) := one_le_pow₀ w1
  have m0 : 0 < (w:ℝ)^(Extra.D+1) := lt_of_lt_of_le one_pos m1
  have len (h k : Deck w) (ω : Fin w × Bool) : ((box G w).way h k ω).length ≤ L :=
    strand_length h k ω
  have cost : L * (2*c * Real.exp (2*c*L)) ≤ 5/4*κ := by
    have := mul_le_mul_of_nonneg_left ex κ0
    calc _ = κ * Real.exp κ := by change _ = 2*c*L * Real.exp (2*c*L); ring
      _ ≤ _ := this
      _ = _ := by ring
  have df := (box G w).defect_le (N := N) hb len box_count
  rw [xb,m] at df
  let δ := 5/4*κ/(w:ℝ)^(Extra.D+1)
  have δ0 : 0 ≤ δ := by positivity
  have hδ : (box G w).defect N (β / Fintype.card N) ≤ δ :=
    df.trans (div_le_div_of_nonneg_right cost m0.le)
  have δ1 : δ ≤ 1/100 := (div_le_self (by positivity) m1).trans (by linarith only [κ1])
  have small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1 := by
    rw [← hc]
    have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
    have : 1 * c ≤ ((Extra.D+2) * (w+1)) * c :=
      mul_le_mul_of_nonneg_right (by nlinarith only [d0,w1]) c0.le
    linarith only [this,s]
  have hd : (2*((rects : ℕ) * width R P (w+1)) + √(2*Fintype.card N) * √(lack R P (w+1) (w+1)))^2 ≤
      Fintype.card N/2 := by
    change (2*((rects : ℕ) * width R P (w+1)) + width R P (w+1))^2 ≤ _
    have e : (2*((rects : ℕ) * width R P (w+1)) + width R P (w+1))^2 =
        (2*(rects : ℕ)+1)^2 * width R P (w+1)^2 := by ring
    rw [e,width_sq l]
    have := mul_le_mul_of_nonneg_left g (half_pos n0).le
    linarith only [this]
  obtain ⟨pv,en⟩ := (box G w).trial_energy l hβ.le (Nat.le_add_left 1 w) mast_upright mast_route
    (tour_near l hβ.le) hd
  have t := (box G w).tension_le l hβ small (Nat.le_add_left 1 w) δ0 hδ δ1
    (fun h h' ω k k' ω' => ((box G w).excess_le hb len h h' ω k k' ω').trans (by
      rw [xb]
      linarith only [cost,κ1])) (trial_pair mast_upright) pv en
  have r0 : (0:ℝ) < (w+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos w)
  refine le_of_mul_le_mul_right (t.trans_eq ?_) r0
  change 4*(5/4*κ/(w:ℝ)^(Extra.D+1)) = _
  rw [κe]
  push_cast
  ring

end

end
end Theory.WilsonLoom
