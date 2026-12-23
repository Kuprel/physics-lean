import math.WilsonScore
import math.WilsonGenerators
import math.WilsonSkew
import math.WilsonTension

/-!
# The response of a Wilson loop to moves of its time links

Take an infinite-volume limit P of the Wilson laws and an r × T loop, T links of which point in
the time direction. For every step j < T the time links of this step move along a one-parameter
subgroup of the gauge group. The link of the loop moves with speed one, the others with speeds
a j y, and the directions are carried to the site y by frames which read only later links.

The loop turns by the same factor for every j (`ring_nudge`). The score of the step j does not
change along the moves of earlier steps, so the scores of different steps are orthogonal. The
inequality of Cramér and Rao then bounds the mean loop W (`response`):

  (C/N) l T² W² ≤ (∑ j, J j) (1 - W²),   l = N²/β.

Here C is the Casimir sum and J j bounds the second derivatives of the plaquettes of the step j.
-/

set_option autoImplicit false

namespace Theory.WilsonResponse
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCharge Theory.WilsonStrongCoupling
open Theory.WilsonTension Theory.WilsonGenerators Theory.WilsonScore
open Theory.WilsonPair (cost cost_cont)
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

/-! ## Moves of the time links of one step -/

section
variable [Extra]
variable {G : Type} [Group G]

/-- Frames at the sites which read only spatial links and time links after the step j. -/
structure Frames [TopologicalSpace G] (j : ℕ) (V : (Cell → G) → (Axis → ℤ) → G) : Prop where
  cont : ∀ y, Continuous fun x => V x y
  later : ∀ x x' : Cell → G, (∀ e : Cell, (e.2 = 0 → (j:ℤ) < e.1 0) → x e = x' e) → V x = V x'

/-- The set S consists of time links of the step j, and the speed a vanishes on the others. -/
structure Support (j : ℕ) (a : (Axis → ℤ) → ℝ) (S : Finset Cell) : Prop where
  base : ∀ e ∈ S, e.2 = 0 ∧ e.1 0 = j
  rest : ∀ y : Axis → ℤ, y 0 = j → (y,(0 : Axis)) ∉ S → a y = 0

variable (θ : ℝ → G) (V : (Cell → G) → (Axis → ℤ) → G) (a : (Axis → ℤ) → ℝ) (S : Finset Cell)

/-- The factors on the links of S. -/
def factor (t : ℝ) (x : Cell → G) : S → G := fun e =>
  (V x e.1.1)⁻¹ * θ (t * a e.1.1) * V x e.1.1

/-- The configuration after the move. -/
def nudge (t : ℝ) (x : Cell → G) : Cell → G := x * fill S (factor θ V a S t x)

variable {θ V a S} {i j : ℕ}

theorem fill_off (s : Support j a S) (u : S → G) (x : Cell → G) {e : Cell}
    (h : e.2 = 0 → e.1 0 ≠ j) : (x * fill S u) e = x e := by
  have n : e ∉ S := fun m => h (s.base e m).1 (s.base e m).2
  rw [Pi.mul_apply,fill_away S u n,mul_one]

theorem nudge_off (s : Support j a S) (t : ℝ) (x : Cell → G) {e : Cell}
    (h : e.2 = 0 → e.1 0 ≠ j) : nudge θ V a S t x e = x e := fill_off s _ x h

theorem nudge_at (s : Support j a S) (z : θ 0 = 1) (t : ℝ) (x : Cell → G) {y : Axis → ℤ}
    (hy : y 0 = j) :
    nudge θ V a S t x (y,0) = x (y,0) * ((V x y)⁻¹ * θ (t * a y) * V x y) := by
  rw [nudge,Pi.mul_apply]
  by_cases h : (y,(0:Axis)) ∈ S
  · rw [fill_here S _ ⟨(y,0),h⟩]
    rfl
  rw [fill_away S _ h,s.rest y hy h,mul_zero,z]
  group

theorem nudge_still (s : Support j a S) (z : θ 0 = 1) (t : ℝ) (x : Cell → G) {y : Axis → ℤ}
    (hy : y 0 = j → a y = 0) : nudge θ V a S t x (y,0) = x (y,0) := by
  by_cases h : y 0 = j
  · rw [nudge_at s z t x h,hy h,mul_zero,z]
    group
  exact nudge_off s t x fun _ => h

variable [TopologicalSpace G]

theorem frames_fill {V' : (Cell → G) → (Axis → ℤ) → G} (F : Frames i V') (s : Support j a S)
    (h : j ≤ i) (u : S → G) (x : Cell → G) : V' (x * fill S u) = V' x :=
  F.later _ _ fun e he => fill_off s u x fun h0 k => by
    have := he h0
    omega

theorem factor_fill (F : Frames j V) (s : Support j a S) (t : ℝ) (x : Cell → G) (u : S → G) :
    factor θ V a S t (x * fill S u) = factor θ V a S t x := by
  funext e
  simp only [factor,frames_fill F s le_rfl]

omit [TopologicalSpace G] in
theorem nudge_zero (z : θ 0 = 1) (x : Cell → G) : nudge θ V a S 0 x = x := by
  have e : factor θ V a S 0 x = 1 := by
    funext e
    simp only [factor,zero_mul,z,Pi.one_apply]
    group
  have o : fill S (1 : S → G) = 1 := by
    funext i
    by_cases h : i ∈ S <;> simp [fill,h]
  rw [nudge,e,o,mul_one]

theorem nudge_add (F : Frames j V) (s : Support j a S) (add : ∀ s t, θ (s + t) = θ s * θ t)
    (t t' : ℝ) (x : Cell → G) :
    nudge θ V a S (t + t') x = nudge θ V a S t' (nudge θ V a S t x) := by
  have e : factor θ V a S t' (nudge θ V a S t x) = factor θ V a S t' x := factor_fill F s _ _ _
  rw [nudge,nudge,e,nudge,mul_assoc,← fill_mul]
  congr 2
  funext e
  simp only [factor,Pi.mul_apply,add_mul,add]
  group

variable [IsTopologicalGroup G]

theorem factor_cont (F : Frames j V) (t : ℝ) : Continuous (factor θ V a S t) := by
  refine continuous_pi fun e => ?_
  have c := F.cont e.1.1
  unfold factor
  fun_prop

theorem nudge_cont (F : Frames j V) (t : ℝ) : Continuous (nudge θ V a S t) :=
  continuous_id.mul ((fill_cont S).comp (factor_cont F t))

end

/-! ## Plaquettes which stand on the links of one step -/

section
variable [Extra]
variable {G : Type} [Group G]

/-- The upper spatial link of a plaquette, read in the frames. -/
def upper (V : (Cell → G) → (Axis → ℤ) → G) (p : (Axis → ℤ) × Plane) (x : Cell → G) : G :=
  V x p.1 * x (p.1 + unit 0,p.2.val.2) * (V x (p.1 + unit p.2.val.2))⁻¹

/-- The other three links of the plaquette. -/
def lower (V : (Cell → G) → (Axis → ℤ) → G) (p : (Axis → ℤ) × Plane) (x : Cell → G) : G :=
  V x (p.1 + unit p.2.val.2) * (x (p.1 + unit p.2.val.2,0))⁻¹ * (x (p.1,p.2.val.2))⁻¹ *
    x (p.1,0) * (V x p.1)⁻¹

/-- The first link of p is a time link of the step j. -/
def Stands (j : ℕ) (p : (Axis → ℤ) × Plane) : Prop := p.2.val.1 = 0 ∧ p.1 0 = j

theorem stands_ne {j : ℕ} {p : (Axis → ℤ) × Plane} (h : Stands j p) : p.2.val.2 ≠ 0 := fun k => by
  have := p.2.property
  rw [h.1,k] at this
  exact absurd this (lt_irrefl _)

theorem stands_side {j : ℕ} {p : (Axis → ℤ) × Plane} (h : Stands j p) :
    (p.1 + unit p.2.val.2) 0 = j := by
  rw [Pi.add_apply,h.2,unit,Pi.single_eq_of_ne (stands_ne h).symm,add_zero]

theorem face_split (V : (Cell → G) → (Axis → ℤ) → G) {j : ℕ} {p : (Axis → ℤ) × Plane}
    (h : Stands j p) (x : Cell → G) : (grid unit).face p x =
      x (p.1,0) * (V x p.1)⁻¹ * (upper V p x * lower V p x) * (x (p.1,0) * (V x p.1)⁻¹)⁻¹ := by
  simp only [Sides.face,grid,h.1,upper,lower]
  group

variable {θ : ℝ → G} {V : (Cell → G) → (Axis → ℤ) → G} {a : (Axis → ℤ) → ℝ} {S : Finset Cell}
  {i j : ℕ} [TopologicalSpace G]

theorem upper_nudge {V' : (Cell → G) → (Axis → ℤ) → G} (F : Frames i V') (s : Support j a S)
    (h : j ≤ i) {p : (Axis → ℤ) × Plane} (st : Stands i p) (t : ℝ) (x : Cell → G) :
    upper V' p (nudge θ V a S t x) = upper V' p x := by
  have e : V' (nudge θ V a S t x) = V' x := frames_fill F s h _ x
  rw [upper,upper,e,nudge_off s t x fun k => absurd k (stands_ne st)]

theorem lower_nudge (F : Frames j V) (s : Support j a S) (z : θ 0 = 1)
    (neg : ∀ t, θ (-t) = (θ t)⁻¹) {p : (Axis → ℤ) × Plane} (st : Stands j p) (t : ℝ)
    (x : Cell → G) : lower V p (nudge θ V a S t x) =
      θ (t * -a (p.1 + unit p.2.val.2)) * lower V p x * θ (t * a p.1) := by
  have e : V (nudge θ V a S t x) = V x := frames_fill F s le_rfl _ x
  rw [lower,lower,e,nudge_off s t x (e := (p.1,p.2.val.2)) fun k => absurd k (stands_ne st),
    nudge_at s z t x st.2,nudge_at s z t x (stands_side st),mul_neg,neg]
  group

theorem lower_later {V' : (Cell → G) → (Axis → ℤ) → G} (F : Frames i V') (s : Support j a S)
    (h : j < i) {p : (Axis → ℤ) × Plane} (st : Stands i p) (t : ℝ) (x : Cell → G) :
    lower V' p (nudge θ V a S t x) = lower V' p x := by
  have e : V' (nudge θ V a S t x) = V' x := frames_fill F s h.le _ x
  have q := st.2
  have q' := stands_side st
  rw [lower,lower,e,nudge_off s t x (e := (p.1,p.2.val.2)) fun k => absurd k (stands_ne st),
    nudge_off s t x (e := (p.1,0)) fun _ => by dsimp only; omega,
    nudge_off s t x (e := (p.1 + unit p.2.val.2,0)) fun _ => by dsimp only; omega]

variable [IsTopologicalGroup G]

theorem upper_cont (F : Frames j V) (p : (Axis → ℤ) × Plane) : Continuous (upper V p) := by
  have a := F.cont p.1
  have b := F.cont (p.1 + unit p.2.val.2)
  unfold upper
  fun_prop

theorem lower_cont (F : Frames j V) (p : (Axis → ℤ) × Plane) : Continuous (lower V p) := by
  have a := F.cont p.1
  have b := F.cont (p.1 + unit p.2.val.2)
  unfold lower
  fun_prop

end

/-! ## The score of one step -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  {R : Colour G N} {K : Type} [Fintype K] {C : ℝ}

/-- The derivative of the action of the plaquettes in B along the direction k. -/
def push (g : Generators R K C) (β : ℝ) (V : (Cell → G) → (Axis → ℤ) → G)
    (a : (Axis → ℤ) → ℝ) (B : Finset ((Axis → ℤ) × Plane)) (k : K) (x : Cell → G) : ℝ :=
  -(β / Fintype.card N) * ∑ p ∈ B, (bracket (a p.1) (a (p.1 + unit p.2.val.2)) (g.X k)
    (R.ρ (upper V p x)) * R.ρ (lower V p x)).trace.re

/-- The second derivative. -/
def bend (g : Generators R K C) (β : ℝ) (V : (Cell → G) → (Axis → ℤ) → G)
    (a : (Axis → ℤ) → ℝ) (B : Finset ((Axis → ℤ) × Plane)) (k : K) (x : Cell → G) : ℝ :=
  -(β / Fintype.card N) * ∑ p ∈ B, (bracket (a p.1) (a (p.1 + unit p.2.val.2)) (g.X k)
    (bracket (a p.1) (a (p.1 + unit p.2.val.2)) (g.X k) (R.ρ (upper V p x))) *
      R.ρ (lower V p x)).trace.re

variable (g : Generators R K C) {β : ℝ} {V : (Cell → G) → (Axis → ℤ) → G}
  {a : (Axis → ℤ) → ℝ} {S : Finset Cell} {B : Finset ((Axis → ℤ) × Plane)} {i j : ℕ}

theorem push_later (F : Frames i V) {V' : (Cell → G) → (Axis → ℤ) → G}
    {a' : (Axis → ℤ) → ℝ} (s : Support j a' S) (st : ∀ p ∈ B, Stands i p) (h : j < i)
    (θ : ℝ → G) (k : K) (t : ℝ) (x : Cell → G) :
    push g β V a B k (nudge θ V' a' S t x) = push g β V a B k x := by
  unfold push
  refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
  rw [upper_nudge F s h.le (st p hp),lower_later F s h (st p hp)]

theorem load_deriv (F : Frames j V) (s : Support j a S) (st : ∀ p ∈ B, Stands j p) (k : K)
    (x : Cell → G) : HasDerivAt (fun t => load R β B (nudge (g.flow k) V a S t x))
      (push g β V a B k x) 0 := by
  have e (t : ℝ) : load R β B (nudge (g.flow k) V a S t x) = ∑ p ∈ B, (β - β / Fintype.card N *
      (R.ρ (upper V p x) * R.ρ (g.flow k (t * -a (p.1 + unit p.2.val.2)) * lower V p x *
        g.flow k (t * a p.1))).trace.re) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [cost,face_split V (st p hp),R.invariant,upper_nudge F s le_rfl (st p hp),
      lower_nudge F s (g.zero k) (g.neg k) (st p hp),Colour.trace,map_mul]
    ring
  simp only [e]
  have d := HasDerivAt.fun_sum (u := B) fun p _ => ((g.pair_deriv k (a p.1)
    (a (p.1 + unit p.2.val.2)) (R.ρ (upper V p x)) (lower V p x)).const_mul
      (β / Fintype.card N)).const_sub β
  refine d.congr_deriv ?_
  rw [push,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem push_deriv (F : Frames j V) (s : Support j a S) (st : ∀ p ∈ B, Stands j p) (k : K)
    (x : Cell → G) : HasDerivAt (fun t => push g β V a B k (nudge (g.flow k) V a S t x))
      (bend g β V a B k x) 0 := by
  have e (t : ℝ) : push g β V a B k (nudge (g.flow k) V a S t x) = -(β / Fintype.card N) *
      ∑ p ∈ B, (bracket (a p.1) (a (p.1 + unit p.2.val.2)) (g.X k) (R.ρ (upper V p x)) *
        R.ρ (g.flow k (t * -a (p.1 + unit p.2.val.2)) * lower V p x *
          g.flow k (t * a p.1))).trace.re := by
    unfold push
    refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
    rw [upper_nudge F s le_rfl (st p hp),lower_nudge F s (g.zero k) (g.neg k) (st p hp)]
  simp only [e]
  exact (HasDerivAt.fun_sum (u := B) fun p _ => g.pair_deriv k (a p.1)
    (a (p.1 + unit p.2.val.2)) _ (lower V p x)).const_mul _

variable [IsTopologicalGroup G]

theorem push_cont (F : Frames j V) (k : K) : Continuous (push g β V a B k) := by
  have c := R.cont
  exact continuous_const.mul (continuous_finsetSum _ fun p _ => trace_cont
    ((bracket_cont (c.comp (upper_cont F p)) _ _ _).mul (c.comp (lower_cont F p))))

theorem bend_cont (F : Frames j V) (k : K) : Continuous (bend g β V a B k) := by
  have c := R.cont
  exact continuous_const.mul (continuous_finsetSum _ fun p _ => trace_cont
    ((bracket_cont (bracket_cont (c.comp (upper_cont F p)) _ _ _) _ _ _).mul
      (c.comp (lower_cont F p))))

variable [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
  {P : Measure (Cell → G)}

/-- The state P has the score `push` along the moves of one step. -/
theorem nudge_score (h : Limit R ν β P) (F : Frames j V) (s : Support j a S)
    (hB : ∀ e ∈ S, around unit e ⊆ B) (st : ∀ p ∈ B, Stands j p) (k : K) :
    Score P (nudge (g.flow k) V a S) (push g β V a B k) := by
  have := h.prob
  exact score_of_move (nudge_zero (g.zero k)) (nudge_add F s (g.add k)) (nudge_cont F)
    (load_cont R β B) (push_cont g F k) (load_deriv g F s st k) fun t f cf =>
      h.skew hB (factor_cont F t) (fun x u => factor_fill F s t x u) ⟨f,cf⟩

end
end
end Theory.WilsonResponse
