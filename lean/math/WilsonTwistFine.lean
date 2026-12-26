import math.WilsonTwistNear
import math.WilsonTwist
/-!
# Lines of type a compared with symmetric lines, with constants which do not depend on the number of colours

`Limit.twist_fine` is the step from level j to level j+1 for the difference of the two families of lines. All bounds of the
first order are used one level higher than the result, since the second-order terms are products. The constant depends only on
m and on the dimension.

The estimate `twist_near` holds for each field which is quiet near the site 0. The sum of all differences near this site at
the height s is `uproar`. The field is quiet with a multiple of this sum as a bound (`quiet_uproar`), and the size of the sum
is at most a constant times η (`uproar_small`). So `twist_near` can be integrated.
-/

set_option autoImplicit false

namespace Theory.WilsonTwistFine
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat
open Theory.WilsonSlack Theory.WilsonTwist Theory.WilsonTwistStep
open Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonBendLevel Theory.WilsonFineLine
open scoped Matrix BigOperators
noncomputable section

/-! ## The differences near a site -/

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

section
variable (q : ℕ) (a : Axis) (m j : ℕ) (c : Axis) (y : Cell → Uni N) (v : Axis → ℤ) (e : Axis) (s t : ℤ)

/-- The line over the site v and the line at the height s, carried back by the poles. -/
def tilt : ℝ := if e = a then 0 else level q (dragged a e m j y (wide m ^ j • v) s)

/-- All differences at one line. -/
def jar : ℝ := ∑ e', curl q (knits univ m j y) v e e' + level q (skewed a e m j y (wide m ^ j • v)) +
    tilt q a m j y v e s + 𝔼 t ∈ stretch m j, tilt q a m j y v e t

/-- The defects of the paths for t blocks and the rest s. -/
def delay : ℝ := level q (off (slack a m j y 0 0 (wide m ^ j * t + s))) +
  level q (off (slack a m j y (wide m ^ j • wide m • unit c) 0 (wide m ^ j * t + s))) +
    ∑ b ∈ brick (others a) m, level q (off (slack a m j y ((wide m ^ j * t + s) • unit a) b (wide m ^ (j+1))))

/-- The sum of all differences near the site 0 at the height s. -/
def uproar : ℝ := ∑ v ∈ brick univ (3*m+1), ∑ e, jar q a m j y v e s +
  ∑ t ∈ Finset.Icc (-(m:ℤ)) m, delay q a m j c y s t

variable [Nonempty N]

theorem tilt_nonneg : 0 ≤ tilt q a m j y v e s := by
  unfold tilt
  split_ifs
  · exact le_rfl
  · exact level_nonneg _ _

theorem curls_nonneg : 0 ≤ ∑ e', curl q (knits univ m j y) v e e' := sum_nonneg fun _ _ => level_nonneg _ _

theorem tilts_nonneg : 0 ≤ 𝔼 t ∈ stretch m j, tilt q a m j y v e t :=
  expect_nonneg fun _ _ => tilt_nonneg _ _ _ _ _ _ _ _

theorem jar_nonneg : 0 ≤ jar q a m j y v e s :=
  add_nonneg (add_nonneg (add_nonneg (curls_nonneg q m j y v e) (level_nonneg _ _))
    (tilt_nonneg q a m j y v e s)) (tilts_nonneg q a m j y v e)

theorem delay_nonneg : 0 ≤ delay q a m j c y s t :=
  add_nonneg (add_nonneg (level_nonneg _ _) (level_nonneg _ _)) (sum_nonneg fun _ _ => level_nonneg _ _)

theorem uproar_nonneg : 0 ≤ uproar q a m j c y s :=
  add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => jar_nonneg _ _ _ _ _ _ _ _)
    (sum_nonneg fun _ _ => delay_nonneg _ _ _ _ _ _ _ _)

variable {v t} in
theorem jar_le (hv : v ∈ brick univ (3*m+1)) : jar q a m j y v e s ≤ uproar q a m j c y s := by
  have p := single_le_sum (f := fun e => jar q a m j y v e s) (fun e _ => jar_nonneg q a m j y v e s) (mem_univ e)
  have r := single_le_sum (f := fun v => ∑ e, jar q a m j y v e s)
    (fun v _ => sum_nonneg fun e _ => jar_nonneg q a m j y v e s) hv
  have u : 0 ≤ ∑ t ∈ Finset.Icc (-(m:ℤ)) m, delay q a m j c y s t :=
    sum_nonneg fun t _ => delay_nonneg q a m j c y s t
  unfold uproar
  linarith only [p,r,u]

variable {v t} in
theorem delay_le (ht : |t| ≤ m) : delay q a m j c y s t ≤ uproar q a m j c y s := by
  have p := single_le_sum (f := fun t => delay q a m j c y s t) (fun t _ => delay_nonneg q a m j c y s t)
    (Finset.mem_Icc.mpr (abs_le.mp ht))
  have r : 0 ≤ ∑ v ∈ brick univ (3*m+1), ∑ e, jar q a m j y v e s :=
    sum_nonneg fun v _ => sum_nonneg fun e _ => jar_nonneg q a m j y v e s
  unfold uproar
  linarith only [p,r]

variable {e} in
/-- The lines at two heights in their gauges. -/
theorem thins_tilt (he : e ≠ a) : level q ((thins a m j y s (v,e) : Matrix N N ℂ) -
    (thins a m j y 0 (v,e) : Matrix N N ℂ)) = tilt q a m j y v e s := by
  have k (s : ℤ) : thins a m j y s (v,e) = base a m j y v *
      (poles a m j y (wide m ^ j • v) s * cord (others a) m j y (wide m ^ j • v + s • unit a) e *
        (poles a m j y (wide m ^ j • v + wide m ^ j • unit e) s)⁻¹) * (base a m j y (v + unit e))⁻¹ := by
    have r := knits_cord (others a) m j y (s • unit a) e v
    change WilsonTwistStep.lift a m j y s v * knits (others a) m j (shift (s • unit a) y) (v,e) *
      (WilsonTwistStep.lift a m j y s (v + unit e))⁻¹ = _
    rw [r,WilsonTwistStep.lift,WilsonTwistStep.lift,smul_add,add_comm (s • unit a)]
    group
  rw [k,k,gap_right q,gap_left q,tilt,ite_eq_right he,poles_zero,poles_zero,inv_one,mul_one,one_mul,zero_smul,add_zero,
    level_sub_rev]
  rfl

/-- **The field is quiet** with a multiple of the sum of all differences as a bound. -/
theorem quiet_uproar : Quiet q a m j y c fun s => rate m * uproar q a m j c y s := by
  have n0 (s : ℤ) := uproar_nonneg q a m j c y s
  have up {A : ℝ} {s : ℤ} (h : A ≤ uproar q a m j c y s) : A ≤ rate m * uproar q a m j c y s :=
    h.trans (le_mul_of_one_le_left (n0 s) (rate_one m))
  have sym (s : ℤ) (v : Axis → ℤ) (hv : v ∈ brick univ (3*m+1)) (e : Axis) :
      level q (off (hubs m j y (v,e))) ≤ (rate m - 1) * uproar q a m j c y s := by
    have flat : WilsonBendLevel.Calm q (knits univ m j y) univ (3*m+1) (uproar q a m j c y s) :=
      fun w hw e _ e' _ => by
        have p := single_le_sum (f := fun e' => curl q (knits univ m j y) w e e')
          (fun e' _ => level_nonneg _ _) (mem_univ e')
        have r := jar_le q a m j c y e s hw
        have r1 := tilt_nonneg q a m j y w e s
        have r2 := tilts_nonneg q a m j y w e
        have r3 := level_nonneg q (skewed a e m j y (wide m ^ j • w))
        unfold jar at r
        linarith only [p,r,r1,r2,r3]
    refine (comb_flat (n0 s) flat hv (mem_univ e)).trans_eq ?_
    unfold rate
    ring
  have typ (s : ℤ) (v : Axis → ℤ) (hv : v ∈ brick univ (3*m+1)) (e : Axis) :
      level q (off (frames a m j y (v,e))) ≤ (rate m - 1) * uproar q a m j c y s +
        level q (skewed a e m j y (wide m ^ j • v)) := by
    have d : level q (off (frames a m j y (v,e)) - off (hubs m j y (v,e))) =
        level q (skewed a e m j y (wide m ^ j • v)) := by
      rw [off_sub,frames_twist,hubs_hub,gap_right q,gap_left q]
      rfl
    have p := level_add q (off (hubs m j y (v,e))) (off (frames a m j y (v,e)) - off (hubs m j y (v,e)))
    rw [add_sub_cancel,d] at p
    linarith only [p,sym s v hv e]
  refine ⟨fun s _ v hv e => ?_,fun s _ v hv e => ?_,fun s _ v hv e he => ?_,fun s _ t ht => ?_,
    fun s _ t ht => ?_,fun s _ t ht b hb => ?_⟩
  · linarith only [sym s v hv e,n0 s]
  · have p := typ s v hv e
    have r := jar_le q a m j c y e s hv
    have r1 := tilt_nonneg q a m j y v e s
    have r2 := tilts_nonneg q a m j y v e
    have r3 := curls_nonneg q m j y v e
    unfold jar at r
    linarith only [p,r,r1,r2,r3]
  · have p := typ s v hv e
    have r := jar_le q a m j c y e s hv
    have r3 := curls_nonneg q m j y v e
    have d := level_mid_sub q (s := stretch m j) (o := 0) (u := fun s => thins a m j y s (v,e))
    rw [← frames_mid he,expect_congr rfl fun t _ => thins_tilt q a m j y v t he] at d
    have w := level_add q (off (frames a m j y (v,e))) (off (thins a m j y s (v,e)) - off (frames a m j y (v,e)))
    have z := level_tri q (thins a m j y s (v,e) : Matrix N N ℂ) (thins a m j y 0 (v,e) : Matrix N N ℂ)
      (frames a m j y (v,e) : Matrix N N ℂ)
    rw [thins_tilt q a m j y v s he,level_sub_rev q (thins a m j y 0 (v,e) : Matrix N N ℂ)] at z
    rw [add_sub_cancel,off_sub] at w
    unfold jar at r
    linarith only [p,r,r3,d,w,z]
  · refine up (le_trans ?_ (delay_le q a m j c y s ht))
    exact (le_add_of_nonneg_right (level_nonneg _ _)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => level_nonneg _ _))
  · refine up (le_trans ?_ (delay_le q a m j c y s ht))
    exact (le_add_of_nonneg_left (level_nonneg _ _)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => level_nonneg _ _))
  · refine up (le_trans ?_ (delay_le q a m j c y s ht))
    have p := single_le_sum (f := fun b =>
      level q (off (slack a m j y ((wide m ^ j * t + s) • unit a) b (wide m ^ (j+1)))))
        (fun _ _ => level_nonneg _ _) hb
    exact p.trans (le_add_of_nonneg_left (add_nonneg (level_nonneg _ _) (level_nonneg _ _)))

end
end

/-! ## The sizes of the differences -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
  [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)} {a : Axis} {m j q : ℕ} {η : ℝ}

theorem slack_at (h : Limit R ν β P) {b : Axis → ℤ} {s : ℤ}
    (k : Fine P q (fun y => (slack a m j (field R y) 0 b s : Matrix N N ℂ) - 1) η) (X : Axis → ℤ) :
    Small P (2^(q+1)) (fun y => level q (off (slack a m j (field R y) X b s))) η := by
  have := h.prob
  exact (h.fine_move (F := fun y => (slack a m j y 0 b s : Matrix N N ℂ) - 1) k X).small.of_eq fun y => by
    rw [slack_shift,zero_add,off]

theorem tilt_small (h : Limit R ν β P) (η0 : 0 ≤ η) {s : ℤ} (hs : s ∈ stretch m j)
    (h3 : ∀ c, c ≠ a → ∀ s : ℤ, |s| ≤ wide m ^ j → Fine P q (fun y => dragged a c m j (field R y) 0 s) η)
    (v : Axis → ℤ) (e : Axis) : Small P (2^(q+1)) (fun y => tilt q a m j (field R y) v e s) η := by
  have := h.prob
  unfold tilt
  split_ifs with he
  · exact Small.zero.mono η0
  · have s1 : |s| ≤ wide m ^ j := by
      have p := span_eq m j
      have r := span_nonneg m j
      rw [mem_stretch] at hs
      rw [abs_le]
      constructor <;> omega
    exact (h.fine_move (F := fun y => dragged a e m j y 0 s) (h3 e he s s1) (wide m ^ j • v)).small.of_eq
      fun y => by rw [dragged_shift,zero_add]

/-- **The sum of all differences** has a size of the order η, uniformly in the level. -/
theorem uproar_small (h : Limit R ν β P)
    (h1 : ∀ c c', Fine P q (fun y => plaq (knits univ m j (field R y)) 0 c c') η)
    (h2 : ∀ c, Fine P q (fun y => skewed a c m j (field R y) 0) η)
    (h3 : ∀ c, c ≠ a → ∀ s : ℤ, |s| ≤ wide m ^ j → Fine P q (fun y => dragged a c m j (field R y) 0 s) η)
    (h4 : ∀ s : ℤ, |s| ≤ wide m ^ (j+1) → ∀ b ∈ brick (others a) m,
      Fine P q (fun y => (slack a m j (field R y) 0 b s : Matrix N N ℂ) - 1) η)
    (c : Axis) {s : ℤ} (hs : s ∈ stretch m j) :
    Small P (2^(q+1)) (fun y => uproar q a m j c (field R y) s) (WilsonTwistStep.total m * η) := by
  have := h.prob
  have hq := exponent_pos q
  have η0 : 0 ≤ η := (h2 0).nonneg
  have p := pow_pos (wide_pos m) (j+1)
  have b1 (v : Axis → ℤ) (e e' : Axis) :
      Small P (2^(q+1)) (fun y => curl q (knits univ m j (field R y)) v e e') η :=
    (h.fine_move (F := fun y => plaq (knits univ m j y) 0 e e') (h1 e e') (wide m ^ j • v)).small.of_eq fun y => by
      rw [plaq_knits,zero_add]
      rfl
  have b2 (v : Axis → ℤ) (e : Axis) :
      Small P (2^(q+1)) (fun y => level q (skewed a e m j (field R y) (wide m ^ j • v))) η :=
    (h.fine_move (F := fun y => skewed a e m j y 0) (h2 e) (wide m ^ j • v)).small.of_eq fun y => by
      rw [skewed_shift,zero_add]
  have J (v : Axis → ℤ) (e : Axis) :
      Small P (2^(q+1)) (fun y => jar q a m j (field R y) v e s) ((Fintype.card Axis + 3) * η) := by
    have k := (((small_const hq fun e' (_ : e' ∈ univ) => b1 v e e').add hq (b2 v e)).add hq
      (tilt_small h η0 hs h3 v e)).add hq
        (Small.expect hq η0 fun t ht => tilt_small h η0 (s := t) ht h3 v e)
    exact k.mono (le_of_eq (by rw [card_univ]; ring))
  have L (t : ℤ) (ht : t ∈ Finset.Icc (-(m:ℤ)) m) :
      Small P (2^(q+1)) (fun y => delay q a m j c (field R y) s t) ((2 + (brick univ m).card) * η) := by
    have far := step_far hs ht
    have k := ((slack_at h (h4 _ far 0 zero_brick) 0).add hq
      (slack_at h (h4 _ far 0 zero_brick) (wide m ^ j • wide m • unit c))).add hq
        (small_const hq fun b hb => slack_at h (h4 (wide m ^ (j+1)) (abs_of_pos p).le b hb)
          ((wide m ^ j * t + s) • unit a))
    refine k.mono ?_
    have r : ((brick (others a) m).card : ℝ) * η ≤ (brick univ m).card * η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast slice_card a m) η0
    linarith only [r]
  have k := (small_const hq fun v (_ : v ∈ brick univ (3*m+1)) =>
    small_const hq fun e (_ : e ∈ univ) => J v e).add hq (small_const hq L)
  exact k.mono (le_of_eq (by rw [card_univ,WilsonTwistStep.total]; ring))

end

/-- **One level.** -/
theorem _root_.Theory.WilsonVacuum.Limit.twist_fine [Extra] (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
      [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
      {P : Measure (Cell → G)}, Limit R ν β P → ∀ {a : Axis} {j n : ℕ} {η ζ S : ℝ},
      (∀ c c', Fine P (n+1) (fun y => plaq (knits univ m j (field R y)) 0 c c') η) →
      (∀ c, Fine P (n+1) (fun y => skewed a c m j (field R y) 0) η) →
      (∀ c, c ≠ a → ∀ s : ℤ, |s| ≤ wide m ^ j → Fine P (n+1) (fun y => dragged a c m j (field R y) 0 s) η) →
      (∀ s : ℤ, |s| ≤ wide m ^ (j+1) → ∀ b ∈ brick (others a) m,
        Fine P (n+1) (fun y => (slack a m j (field R y) 0 b s : Matrix N N ℂ) - 1) η) →
      Fine P n (fun y => 𝔼 b ∈ brick (others a) m,
        ((slack a m j (field R y) 0 b (wide m ^ (j+1)) : Matrix N N ℂ) - 1)) ζ →
      ∀ c, (∀ X : Axis → ℤ, Fine P n (fun y => drift a m j c (field R y) X) S) →
      Fine P n (fun y => skewed a c m (j+1) (field R y) 0) (S + C * (η^2 + ζ)) := by
  have r0 : 0 ≤ rate m := zero_le_one.trans (rate_one m)
  refine ⟨1 + 4000 * bulk m^2 * (rate m * WilsonTwistStep.total m)^2,by positivity,?_⟩
  intro G N _ _ _ _ _ _ _ _ _ _ _ R ν _ _ β P h a j n η ζ S h1 h2 h3 h4 h5 c h6
  have := h.prob
  have q2 := exponent_pos n
  let f (s : ℤ) (y : Cell → G) : ℝ := rate m * uproar (n+1) a m j c (field R y) s
  have F : ∀ s ∈ stretch m j, Small P (2^(n+1)) (fun y => f s y^2) ((rate m * (WilsonTwistStep.total m * η))^2) :=
    fun s hs => ((uproar_small h h1 h2 h3 h4 c hs).const_mul r0).sq_level
  have D := Small.expect q2 (h6 0).nonneg fun b (_ : b ∈ brick univ m) => (h6 (wide m ^ j • b)).small
  have T := Small.expect q2 h5.nonneg fun s (_ : s ∈ stretch m (j+1)) =>
    ((h.fine_move (F := fun y => 𝔼 b ∈ brick (others a) m,
      ((slack a m j y 0 b (wide m ^ (j+1)) : Matrix N N ℂ) - 1)) h5 (s • unit a)).small.of_eq
        (g := fun y => level n (𝔼 b ∈ brick (others a) m,
          off (slack a m j (field R y) (s • unit a) b (wide m ^ (j+1))))) fun y =>
            congrArg (level n) (expect_congr rfl fun b _ => by rw [slack_shift,zero_add,off]))
  have W := (D.add q2 T).add q2 (((F 0 (zero_stretch m j)).add q2
    (Small.expect q2 (sq_nonneg _) F)).const_mul (by positivity : 0 ≤ 2000 * bulk m^2))
  refine Fine.of_small ((skewed_cont a c m (j+1) 0).comp (field_cont R)) (W.mono ?_) fun y => ?_
  · have z := h5.nonneg
    have w : 0 ≤ 4000 * bulk m^2 * (rate m * WilsonTwistStep.total m)^2 * ζ := by positivity
    have u := sq_nonneg η
    calc _ = S + ζ + 4000 * bulk m^2 * (rate m * WilsonTwistStep.total m)^2 * η^2 := by ring
      _ ≤ _ := by linarith only [w,u]
  · have e0 : 0 ≤ 𝔼 s ∈ stretch m j, f s y^2 := expect_nonneg fun _ _ => sq_nonneg _
    have e1 : 0 ≤ f 0 y^2 + 𝔼 s ∈ stretch m j, f s y^2 := add_nonneg (sq_nonneg _) e0
    have e2 := Real.sq_sqrt e1
    have t := twist_near (quiet_uproar (n+1) a m j c (field R y))
      (ρ := √(f 0 y^2 + 𝔼 s ∈ stretch m j, f s y^2))
      ((le_abs_self _).trans (Real.abs_le_sqrt (le_add_of_nonneg_right e0)))
      (by rw [e2]; exact le_add_of_nonneg_left (sq_nonneg _))
    rw [e2] at t
    exact t

end
end Theory.WilsonTwistFine
