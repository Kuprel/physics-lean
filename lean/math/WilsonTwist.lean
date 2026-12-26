import math.WilsonTwistF

/-!
# Lines of type a compared with symmetric lines

For an axis a the lines of level j average over the directions different from a. The lines
`frame a m j y X c` extend them to all directions: in the direction a the line is a product of
poles, and in the other directions it is an average over the position along a. The lines
`cord univ m j` average over all directions at each level. Both families agree up to a change of
gauge `spin a m j` and up to an error of the second order. `Limit.twist_step` is the step from
level j to level j+1.

The estimate `twist_close` holds for each field which is calm near the site 0. The sum of all
differences near this site at the height s is `noise`. The field is calm with a multiple of this sum
as a bound (`calm_noise`), and the norm of the sum is at most a constant times η, where the constant
does not depend on the level (`noise_small`). So `twist_close` can be integrated.
-/

set_option autoImplicit false

namespace Theory.WilsonTwistStep
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat Theory.WilsonBend Theory.WilsonFoldChain
open Theory.WilsonSlack Theory.WilsonTwist
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-! ## The differences near a site -/

section
variable (a : Axis) (m j : ℕ) (c : Axis) (y : Cell → Uni N) (v : Axis → ℤ) (e : Axis) (s t : ℤ)

/-- The line over the site v and the line at the height s, carried back by the poles. -/
def shear : ℝ := if e = a then 0 else
  ‖(cord (others a) m j y (wide m ^ j • v) e : Matrix N N ℂ) -
    (poles a m j y (wide m ^ j • v) s * cord (others a) m j y (wide m ^ j • v + s • unit a) e *
      (poles a m j y (wide m ^ j • v + wide m ^ j • unit e) s)⁻¹ : Uni N)‖

/-- All differences at one line. -/
def jolt : ℝ := ∑ e', bend (knits univ m j y) v e e' +
  ‖(twist a m j e y (wide m ^ j • v) : Matrix N N ℂ) - hub m j e y (wide m ^ j • v)‖ +
    shear a m j y v e s + 𝔼 t ∈ stretch m j, shear a m j y v e t

/-- The defects of the paths for t blocks and the rest s. -/
def lag : ℝ := ‖off (slack a m j y 0 0 (wide m ^ j * t + s))‖ +
  ‖off (slack a m j y (wide m ^ j • wide m • unit c) 0 (wide m ^ j * t + s))‖ +
    ∑ b ∈ brick (others a) m,
      ‖off (slack a m j y ((wide m ^ j * t + s) • unit a) b (wide m ^ (j+1)))‖

/-- The sum of all differences near the site 0 at the height s. -/
def noise : ℝ := ∑ v ∈ brick univ (3*m+1), ∑ e, jolt a m j y v e s +
  ∑ t ∈ Finset.Icc (-(m:ℤ)) m, lag a m j c y s t

theorem shear_nonneg : 0 ≤ shear a m j y v e s := by
  unfold shear
  split_ifs
  · exact le_rfl
  · exact norm_nonneg _

theorem bends_nonneg : 0 ≤ ∑ e', bend (knits univ m j y) v e e' :=
  sum_nonneg fun _ _ => bend_nonneg _ _ _ _

theorem shears_nonneg : 0 ≤ 𝔼 t ∈ stretch m j, shear a m j y v e t :=
  expect_nonneg fun _ _ => shear_nonneg _ _ _ _ _ _ _

theorem jolt_nonneg : 0 ≤ jolt a m j y v e s :=
  add_nonneg (add_nonneg (add_nonneg (bends_nonneg m j y v e) (norm_nonneg _))
    (shear_nonneg a m j y v e s)) (shears_nonneg a m j y v e)

theorem lag_nonneg : 0 ≤ lag a m j c y s t :=
  add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (sum_nonneg fun _ _ => norm_nonneg _)

theorem noise_nonneg : 0 ≤ noise a m j c y s :=
  add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => jolt_nonneg _ _ _ _ _ _ _)
    (sum_nonneg fun _ _ => lag_nonneg _ _ _ _ _ _ _)

variable {v t} in
theorem jolt_le (hv : v ∈ brick univ (3*m+1)) : jolt a m j y v e s ≤ noise a m j c y s := by
  have p := single_le_sum (f := fun e => jolt a m j y v e s) (fun e _ => jolt_nonneg a m j y v e s)
    (mem_univ e)
  have q := single_le_sum (f := fun v => ∑ e, jolt a m j y v e s)
    (fun v _ => sum_nonneg fun e _ => jolt_nonneg a m j y v e s) hv
  have r : 0 ≤ ∑ t ∈ Finset.Icc (-(m:ℤ)) m, lag a m j c y s t :=
    sum_nonneg fun t _ => lag_nonneg a m j c y s t
  unfold noise
  linarith only [p,q,r]

variable {v t} in
theorem lag_le (ht : |t| ≤ m) : lag a m j c y s t ≤ noise a m j c y s := by
  have p := single_le_sum (f := fun t => lag a m j c y s t) (fun t _ => lag_nonneg a m j c y s t)
    (Finset.mem_Icc.mpr (abs_le.mp ht))
  have r : 0 ≤ ∑ v ∈ brick univ (3*m+1), ∑ e, jolt a m j y v e s :=
    sum_nonneg fun v _ => sum_nonneg fun e _ => jolt_nonneg a m j y v e s
  unfold noise
  linarith only [p,r]

variable {e} in
/-- The lines at two heights in their gauges. -/
theorem thins_shear (he : e ≠ a) :
    ‖(thins a m j y s (v,e) : Matrix N N ℂ) - thins a m j y 0 (v,e)‖ = shear a m j y v e s := by
  have k (s : ℤ) : thins a m j y s (v,e) = base a m j y v *
      (poles a m j y (wide m ^ j • v) s * cord (others a) m j y (wide m ^ j • v + s • unit a) e *
        (poles a m j y (wide m ^ j • v + wide m ^ j • unit e) s)⁻¹) *
          (base a m j y (v + unit e))⁻¹ := by
    have r := knits_cord (others a) m j y (s • unit a) e v
    change lift a m j y s v * knits (others a) m j (shift (s • unit a) y) (v,e) *
      (lift a m j y s (v + unit e))⁻¹ = _
    rw [r,lift,lift,smul_add,add_comm (s • unit a)]
    group
  rw [k,k,WilsonBend.dist_mul_right,WilsonBend.dist_mul_left,shear,ite_eq_right he,poles_zero,poles_zero,
    inv_one,mul_one,one_mul,zero_smul,add_zero,norm_sub_rev]

/-- The factor between the differences and the distances from 1. -/
def rate (m : ℕ) : ℝ := Fintype.card Axis * (2 * (3*m+1 : ℕ)) + 1

theorem rate_one (m : ℕ) : 1 ≤ rate m := by
  unfold rate
  have : (0:ℝ) ≤ Fintype.card Axis * (2 * (3*m+1 : ℕ)) := by positivity
  linarith only [this]

/-- **The field is calm** with a multiple of the sum of all differences as a bound. -/
theorem calm_noise : Calm a m j y c fun s => rate m * noise a m j c y s := by
  have n0 (s : ℤ) := noise_nonneg a m j c y s
  have up {A : ℝ} {s : ℤ} (h : A ≤ noise a m j c y s) : A ≤ rate m * noise a m j c y s :=
    h.trans (le_mul_of_one_le_left (n0 s) (rate_one m))
  have sym (s : ℤ) (v : Axis → ℤ) (hv : v ∈ brick univ (3*m+1)) (e : Axis) :
      ‖off (hubs m j y (v,e))‖ ≤ (rate m - 1) * noise a m j c y s := by
    have flat : Flat (knits univ m j y) univ (3*m+1) (noise a m j c y s) := fun w hw e _ e' _ => by
      have p := single_le_sum (f := fun e' => bend (knits univ m j y) w e e')
        (fun e' _ => bend_nonneg _ _ _ _) (mem_univ e')
      have q := jolt_le a m j c y e s hw
      have r1 := shear_nonneg a m j y w e s
      have r2 := shears_nonneg a m j y w e
      have r3 := norm_nonneg ((twist a m j e y (wide m ^ j • w) : Matrix N N ℂ) -
        hub m j e y (wide m ^ j • w))
      unfold jolt at q
      linarith only [p,q,r1,r2,r3]
    refine (comb_flat (n0 s) flat hv (mem_univ e)).trans_eq ?_
    unfold rate
    ring
  have typ (s : ℤ) (v : Axis → ℤ) (hv : v ∈ brick univ (3*m+1)) (e : Axis) :
      ‖off (frames a m j y (v,e))‖ ≤ (rate m - 1) * noise a m j c y s +
        ‖(twist a m j e y (wide m ^ j • v) : Matrix N N ℂ) - hub m j e y (wide m ^ j • v)‖ := by
    have d : ‖off (frames a m j y (v,e)) - off (hubs m j y (v,e))‖ =
        ‖(twist a m j e y (wide m ^ j • v) : Matrix N N ℂ) - hub m j e y (wide m ^ j • v)‖ := by
      rw [off_sub,frames_twist,hubs_hub,WilsonBend.dist_mul_right,WilsonBend.dist_mul_left]
    rw [← d]
    have p := norm_le_norm_add_norm_sub' (off (frames a m j y (v,e))) (off (hubs m j y (v,e)))
    linarith only [p,sym s v hv e]
  refine ⟨fun s _ v hv e => ?_,fun s _ v hv e => ?_,fun s _ v hv e he => ?_,fun s _ t ht => ?_,
    fun s _ t ht => ?_,fun s _ t ht b hb => ?_⟩
  · linarith only [sym s v hv e,n0 s]
  · have p := typ s v hv e
    have q := jolt_le a m j c y e s hv
    have r1 := shear_nonneg a m j y v e s
    have r2 := shears_nonneg a m j y v e
    have r3 := bends_nonneg m j y v e
    unfold jolt at q
    linarith only [p,q,r1,r2,r3]
  · have p := typ s v hv e
    have q := jolt_le a m j c y e s hv
    have r3 := bends_nonneg m j y v e
    have d := norm_mid_sub (s := stretch m j) (o := 0) (u := fun s => thins a m j y s (v,e))
    rw [← frames_mid he,expect_congr rfl fun t _ => thins_shear a m j y v t he] at d
    have w := norm_le_norm_add_norm_sub' (off (thins a m j y s (v,e))) (off (frames a m j y (v,e)))
    have z := norm_sub_le_norm_sub_add_norm_sub (thins a m j y s (v,e) : Matrix N N ℂ)
      (thins a m j y 0 (v,e)) (frames a m j y (v,e))
    rw [thins_shear a m j y v s he,norm_sub_rev (thins a m j y 0 (v,e) : Matrix N N ℂ)] at z
    rw [off_sub] at w
    unfold jolt at q
    linarith only [p,q,r3,d,w,z]
  · refine up (le_trans ?_ (lag_le a m j c y s ht))
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _))
  · refine up (le_trans ?_ (lag_le a m j c y s ht))
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _))
  · refine up (le_trans ?_ (lag_le a m j c y s ht))
    have p := single_le_sum (f := fun b =>
      ‖off (slack a m j y ((wide m ^ j * t + s) • unit a) b (wide m ^ (j+1)))‖)
        (fun _ _ => norm_nonneg _) hb
    exact p.trans (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))

end

/-! ## The norms of the differences -/

/-- The number of differences near a site, which does not depend on the level. -/
def total (m : ℕ) : ℝ := (brick (univ : Finset Axis) (3*m+1)).card *
    (Fintype.card Axis * (Fintype.card Axis + 3)) +
  (Finset.Icc (-(m:ℤ)) m).card * (2 + (brick (univ : Finset Axis) m).card)

theorem slice_card (a : Axis) (m : ℕ) : (brick (others a) m).card ≤ (brick univ m).card := by
  refine card_le_card fun b hb => brick_univ.mpr fun i => ?_
  have k := mem_brick.mp hb i
  split_ifs at k <;> omega

omit [Extra] in
theorem step_far {m j : ℕ} {s t : ℤ} (hs : s ∈ stretch m j) (ht : t ∈ Finset.Icc (-(m:ℤ)) m) :
    |wide m ^ j * t + s| ≤ wide m ^ (j+1) := by
  have p := (pow_pos (wide_pos m) j).le
  have e := span_eq m (j+1)
  have S : span m (j+1) = span m j + wide m ^ j * m := rfl
  have q := span_nonneg m (j+1)
  rw [Finset.mem_Icc] at ht
  rw [mem_stretch] at hs
  have a := mul_le_mul_of_nonneg_left ht.1 p
  have b := mul_le_mul_of_nonneg_left ht.2 p
  rw [mul_neg] at a
  rw [abs_le]
  constructor <;> omega

omit [Extra] in
theorem small_const {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
    {q : ℕ} (hq : 1 ≤ q) {s : Finset ι} {f : ι → Ω → E} {A : ℝ}
    (h : ∀ i ∈ s, Small μ q (f i) A) : Small μ q (fun x => ∑ i ∈ s, f i x) (s.card * A) := by
  have k := Small.sum hq h
  rwa [sum_const,nsmul_eq_mul] at k

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {R : Colour G N}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {a : Axis} {m j q : ℕ} {η : ℝ}

theorem small_move (h : Limit R ν β P) {E : Type*} [NormedAddCommGroup E]
    {f : (Cell → Uni N) → E} {A : ℝ} (hf : Small P q (fun x => f (field R x)) A) (X : Axis → ℤ) :
    Small P q (fun x => f (shift X (field R x))) A := hf.comp (h.translate X)

theorem slack_move (h : Limit R ν β P) {b : Axis → ℤ} {s : ℤ}
    (k : Small P q (fun x => (slack a m j (field R x) 0 b s : Matrix N N ℂ) - 1) η)
    (X : Axis → ℤ) : Small P q (fun x => off (slack a m j (field R x) X b s)) η :=
  (small_move h (f := fun y => (slack a m j y 0 b s : Matrix N N ℂ) - 1) k X).of_eq fun x => by
    rw [slack_shift,zero_add,off]

theorem shear_small (h : Limit R ν β P) (η0 : 0 ≤ η) {s : ℤ} (hs : s ∈ stretch m j)
    (h3 : ∀ c, c ≠ a → ∀ s : ℤ, |s| ≤ wide m ^ j →
      Small P q (fun x => (cord (others a) m j (field R x) 0 c : Matrix N N ℂ) -
        (poles a m j (field R x) 0 s * cord (others a) m j (field R x) (s • unit a) c *
          (poles a m j (field R x) (wide m ^ j • unit c) s)⁻¹ : Uni N)) η)
    (v : Axis → ℤ) (e : Axis) : Small P q (fun x => shear a m j (field R x) v e s) η := by
  unfold shear
  split_ifs with he
  · exact Small.zero.mono η0
  · have s1 : |s| ≤ wide m ^ j := by
      have p := span_eq m j
      have q := span_nonneg m j
      rw [mem_stretch] at hs
      rw [abs_le]
      constructor <;> omega
    refine ((small_move h (f := fun y => (cord (others a) m j y 0 e : Matrix N N ℂ) -
      (poles a m j y 0 s * cord (others a) m j y (s • unit a) e *
        (poles a m j y (wide m ^ j • unit e) s)⁻¹ : Uni N)) (h3 e he s s1)
          (wide m ^ j • v)).of_eq fun x => ?_).norm
    rw [cord_shift,cord_shift,poles_shift,poles_shift,zero_add,add_comm (s • unit a),
      add_comm (wide m ^ j • unit e)]

/-- **The sum of all differences** has a norm of the order η, uniformly in the level. -/
theorem noise_small (h : Limit R ν β P) (hq : 1 ≤ q)
    (h1 : ∀ c c', Small P q (fun x => bend (knits univ m j (field R x)) 0 c c') η)
    (h2 : ∀ c, Small P q (fun x => (twist a m j c (field R x) 0 : Matrix N N ℂ) -
      (hub m j c (field R x) 0 : Matrix N N ℂ)) η)
    (h3 : ∀ c, c ≠ a → ∀ s : ℤ, |s| ≤ wide m ^ j →
      Small P q (fun x => (cord (others a) m j (field R x) 0 c : Matrix N N ℂ) -
        (poles a m j (field R x) 0 s * cord (others a) m j (field R x) (s • unit a) c *
          (poles a m j (field R x) (wide m ^ j • unit c) s)⁻¹ : Uni N)) η)
    (h4 : ∀ s : ℤ, |s| ≤ wide m ^ (j+1) → ∀ b ∈ brick (others a) m,
      Small P q (fun x => (slack a m j (field R x) 0 b s : Matrix N N ℂ) - 1) η)
    (c : Axis) {s : ℤ} (hs : s ∈ stretch m j) :
    Small P q (fun x => noise a m j c (field R x) s) (total m * η) := by
  have η0 : 0 ≤ η := (h2 0).nonneg
  have p := pow_pos (wide_pos m) (j+1)
  have b1 (v : Axis → ℤ) (e e' : Axis) :
      Small P q (fun x => bend (knits univ m j (field R x)) v e e') η :=
    (small_move h (f := fun y => bend (knits univ m j y) 0 e e') (h1 e e')
      (wide m ^ j • v)).of_eq fun x => by rw [knits_shift,bend_shift,zero_add]
  have b2 (v : Axis → ℤ) (e : Axis) :
      Small P q (fun x => (twist a m j e (field R x) (wide m ^ j • v) : Matrix N N ℂ) -
        hub m j e (field R x) (wide m ^ j • v)) η :=
    (small_move h (f := fun y => (twist a m j e y 0 : Matrix N N ℂ) - hub m j e y 0) (h2 e)
      (wide m ^ j • v)).of_eq fun x => by
        rw [(twist_beam a m j e).move,(hub_beam m j e).move,zero_add]
  have J (v : Axis → ℤ) (e : Axis) :
      Small P q (fun x => jolt a m j (field R x) v e s) ((Fintype.card Axis + 3) * η) := by
    have k := (((small_const hq fun e' (_ : e' ∈ univ) => b1 v e e').add hq (b2 v e).norm).add hq
      (shear_small h η0 hs h3 v e)).add hq
        (Small.expect hq η0 fun t ht => shear_small h η0 (s := t) ht h3 v e)
    exact k.mono (le_of_eq (by rw [card_univ]; ring))
  have L (t : ℤ) (ht : t ∈ Finset.Icc (-(m:ℤ)) m) :
      Small P q (fun x => lag a m j c (field R x) s t) ((2 + (brick univ m).card) * η) := by
    have far := step_far hs ht
    have k := ((slack_move h (h4 _ far 0 zero_brick) 0).norm.add hq
      (slack_move h (h4 _ far 0 zero_brick) (wide m ^ j • wide m • unit c)).norm).add hq
        (small_const hq fun b hb => (slack_move h (h4 (wide m ^ (j+1)) (abs_of_pos p).le b hb)
          ((wide m ^ j * t + s) • unit a)).norm)
    refine k.mono ?_
    have r : ((brick (others a) m).card : ℝ) * η ≤ (brick univ m).card * η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast slice_card a m) η0
    linarith only [r]
  have k := (small_const hq fun v (_ : v ∈ brick univ (3*m+1)) =>
    small_const hq fun e (_ : e ∈ univ) => J v e).add hq (small_const hq L)
  exact k.mono (le_of_eq (by rw [card_univ,total]; ring))

end

/-- **One level.** The constant depends on m, on the dimension and on the size of the matrices. -/
theorem _root_.Theory.WilsonVacuum.Limit.twist_step (N : Type) [Fintype N] [DecidableEq N]
    [Nonempty N] (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)},
    Limit R ν β P → ∀ {a : Axis} {j k : ℕ}, 1 ≤ k → ∀ {η ζ S : ℝ},
    (∀ c c', Small P (4*k) (fun x => bend (knits univ m j (field R x)) 0 c c') η) →
    (∀ c, Small P (4*k) (fun x => (twist a m j c (field R x) 0 : Matrix N N ℂ) -
      (hub m j c (field R x) 0 : Matrix N N ℂ)) η) →
    (∀ c, c ≠ a → ∀ s : ℤ, |s| ≤ wide m ^ j →
      Small P (4*k) (fun x => (cord (others a) m j (field R x) 0 c : Matrix N N ℂ) -
        (poles a m j (field R x) 0 s * cord (others a) m j (field R x) (s • unit a) c *
          (poles a m j (field R x) (wide m ^ j • unit c) s)⁻¹ : Uni N)) η) →
    (∀ s : ℤ, |s| ≤ wide m ^ (j+1) → ∀ b ∈ brick (others a) m,
      Small P (4*k) (fun x => (slack a m j (field R x) 0 b s : Matrix N N ℂ) - 1) η) →
    Small P (2*k) (fun x => 𝔼 b ∈ brick (others a) m,
      ((slack a m j (field R x) 0 b (wide m ^ (j+1)) : Matrix N N ℂ) - 1)) ζ →
    ∀ c, (∀ X : Axis → ℤ, Small P (2*k) (fun x => ∑ i ∈ range (2*m+1),
      (relay (hub m j c) c (wide m ^ j) (field R x) X i : Matrix N N ℂ) *
        ((twist a m j c (field R x) (X + ((i:ℤ) * wide m ^ j) • unit c) : Matrix N N ℂ) -
          (hub m j c (field R x) (X + ((i:ℤ) * wide m ^ j) • unit c) : Matrix N N ℂ)) *
        (relay (hub m j c) c (wide m ^ j) (field R x) X (i+1) : Matrix N N ℂ)ᴴ) S) →
    Small P (2*k) (fun x => (twist a m (j+1) c (field R x) 0 : Matrix N N ℂ) -
      (hub m (j+1) c (field R x) 0 : Matrix N N ℂ)) (S + C * (η^2 + ζ)) := by
  have r0 : 0 ≤ rate m := zero_le_one.trans (rate_one m)
  refine ⟨1 + 2200 * bulk m^2 * (rate m * total m)^2,by positivity,?_⟩
  intro G _ _ _ _ _ _ _ _ R ν _ _ β P h a j k hk η ζ S h1 h2 h3 h4 h5 c h6
  have := h.prob
  have q2 : 1 ≤ 2*k := by omega
  let f (s : ℤ) (x : Cell → G) : ℝ := rate m * noise a m j c (field R x) s
  have F : ∀ s ∈ stretch m j, Small P (2*k) (fun x => f s x^2) ((rate m * (total m * η))^2) :=
    fun s hs => by
      have n := noise_small h (by omega) h1 h2 h3 h4 c hs
      rw [show 4*k = 2*(2*k) by ring] at n
      exact (n.const_mul r0).sq.of_eq fun x => by rw [Real.norm_eq_abs,sq_abs]
  have D := Small.expect q2 (h6 0).nonneg fun b (_ : b ∈ brick univ m) => (h6 (wide m ^ j • b)).norm
  have T := Small.expect q2 h5.nonneg fun s (_ : s ∈ stretch m (j+1)) =>
    ((small_move h (f := fun y => 𝔼 b ∈ brick (others a) m,
      ((slack a m j y 0 b (wide m ^ (j+1)) : Matrix N N ℂ) - 1)) h5 (s • unit a)).of_eq
        (g := fun x => 𝔼 b ∈ brick (others a) m,
          off (slack a m j (field R x) (s • unit a) b (wide m ^ (j+1)))) fun x =>
            expect_congr rfl fun b _ => by rw [slack_shift,zero_add,off]).norm
  have W := (D.add q2 T).add q2 (((F 0 (zero_stretch m j)).add q2
    (Small.expect q2 (sq_nonneg _) F)).const_mul (by positivity : 0 ≤ 1100 * bulk m^2))
  refine (W.of_le (cont_int P ?_).aestronglyMeasurable fun x => ?_).mono ?_
  · exact (continuous_subtypeVal.comp ((twist_cont a m (j+1) 0 c).comp (field_cont R))).sub
      (continuous_subtypeVal.comp ((hub_cont m (j+1) 0 c).comp (field_cont R)))
  · have e0 : 0 ≤ 𝔼 s ∈ stretch m j, f s x^2 := expect_nonneg fun _ _ => sq_nonneg _
    have e1 : 0 ≤ f 0 x^2 + 𝔼 s ∈ stretch m j, f s x^2 := add_nonneg (sq_nonneg _) e0
    have e2 := Real.sq_sqrt e1
    have t := twist_close (calm_noise a m j c (field R x))
      (ρ := √(f 0 x^2 + 𝔼 s ∈ stretch m j, f s x^2))
      ((le_abs_self _).trans (Real.abs_le_sqrt (le_add_of_nonneg_right e0)))
      (by rw [e2]; exact le_add_of_nonneg_left (sq_nonneg _))
    rw [e2] at t
    exact t
  · have z := h5.nonneg
    have w : 0 ≤ 2200 * bulk m^2 * (rate m * total m)^2 * ζ := by positivity
    have u := sq_nonneg η
    calc _ = S + ζ + 2200 * bulk m^2 * (rate m * total m)^2 * η^2 := by ring
      _ ≤ _ := by linarith only [w,u]

end
end Theory.WilsonTwistStep
