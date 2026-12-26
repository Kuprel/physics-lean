import math.TraceMatrix
import math.TraceFold
import math.TraceCut
import math.WilsonField
import math.WilsonHalves
import math.WilsonCarrier

/-!
# Mirror images and sums along an axis for matrix functions of the links

A limit of the lattice theory, an axis a and the matrix functions of the links with x_a ≥ 0 form a `Mirror`: the shift
is the translation by one step along a, and the reflection maps x_a to -x_a. So we have two bounds with
constants which do not depend on the number of colours.

* `Limit.fold_fine`: the difference of a function on one side and its mirror image.
* `Limit.total_fine`: let u and v be unitary functions and m a matrix function of the links in the slab 0 ≤ x_a ≤ 1,
  and let the reflection of the slab map u and v to their inverses and m to -u*mv. Then the sum of the first T
  translates of m, carried back with u and v, is at most C√(pT) times the norm of m in L^(4p).
* `Limit.climb_fine`: the change of a function of one slice over T steps, by the change over one step.

The proof of `Limit.total_fine` uses the matrices of twice the size with the blocks u, v and 0, m. Then both
transports are one unitary matrix function, and the sum is a `walk` (`walk_corner`).
-/

set_option autoImplicit false

namespace Theory.WilsonOneSide
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonField Theory.TraceMatrix Theory.TraceState
open Theory.WilsonAxial
open Theory.WilsonCarrier (needs_mono needs_const needs_map needs_two needs_shift shift_none shift_succ
  turnSlab_zero turnSlab_one shift_turnSlab)
open scoped Matrix
noncomputable section

section
variable [Extra] {G N : Type} [Group G] [Fintype N] [DecidableEq N]

/-- The product of the first t translates of u along the axis a. -/
def rise (a : Axis) (u : (Cell → G) → Uni N) : ℕ → (Cell → G) → Uni N
  | 0, _ => 1
  | t+1, x => rise a u t x * u (shift (t • unit a) x)

/-- The sum of the first T translates of m, carried back with u and v. -/
def total (a : Axis) (u v : (Cell → G) → Uni N) (m : (Cell → G) → Matrix N N ℂ) (T : ℕ)
    (x : Cell → G) : Matrix N N ℂ :=
  ∑ t ∈ range T, (rise a u t x : Matrix N N ℂ) * m (shift (t • unit a) x) * (rise a v t x : Matrix N N ℂ)ᴴ

variable [TopologicalSpace G]

/-- A unitary function of the slab 0 ≤ x_a ≤ 1 which the reflection of the slab maps to its inverse. -/
structure Rail (a : Axis) (u : (Cell → G) → Uni N) : Prop where
  cont : Continuous u
  slab : Needs (InSlab a 1) u
  turn : ∀ x, u (turnSlab a 1 x) = (u x)⁻¹

end

/-! ## The mirror of the matrix functions -/

section
open scoped Matrix.Norms.L2Operator
variable [Extra] {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type} [Fintype M] [DecidableEq M]

/-- The functions of finitely many links with x_a ≥ 0. -/
def base (a : Axis) : StarSubalgebra ℂ C(Cell → G,Matrix M M ℂ) where
  carrier := {F | Needs (fun e => 0 ≤ e.1 a) F}
  mul_mem' h k := needs_two h k fun x y => x * y
  one_mem' := needs_const 1
  add_mem' h k := needs_two h k fun x y => x + y
  zero_mem' := needs_const 0
  algebraMap_mem' r := needs_const (algebraMap ℂ (Matrix M M ℂ) r)
  star_mem' h := needs_map h star

/-- The composition with a continuous map of the configurations. -/
def pull (T : C(Cell → G,Cell → G)) : C(Cell → G,Matrix M M ℂ) →⋆ₐ[ℂ] C(Cell → G,Matrix M M ℂ) :=
  ContinuousMap.compStarAlgHom' ℂ (Matrix M M ℂ) T

omit [Group G] [CompactSpace G] in
theorem pull_apply (T : C(Cell → G,Cell → G)) (F : C(Cell → G,Matrix M M ℂ)) (x : Cell → G) :
    pull T F x = F (T x) := rfl

omit [Group G] [CompactSpace G] in
theorem pull_cont (T : C(Cell → G,Cell → G)) : Continuous (pull (M := M) T) :=
  ContinuousMap.continuous_precomp T

omit [Group G] in
/-- A map which preserves the measure preserves the mean. -/
theorem pull_mean [MeasurableSpace G] [Nonempty M] [OpensMeasurableSpace (Cell → G)] {P : Measure (Cell → G)}
    [IsProbabilityMeasure P] {T : C(Cell → G,Cell → G)} (h : MeasurePreserving T P P)
    (F : C(Cell → G,Matrix M M ℂ)) : (mean M P).map (pull T F) = (mean M P).map F := by
  rw [mean_map,mean_map]
  have e := integral_map (μ := P) h.measurable.aemeasurable
    ((trace_cont F).aestronglyMeasurable (μ := P.map T))
  rw [h.map_eq] at e
  exact e.symm

variable [IsTopologicalGroup G]

/-- The reflection of the axis a. -/
def flip (a : Axis) : C(Cell → G,Cell → G) := ⟨reflectAlong a,along_cont a⟩

variable [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {N : Type} [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- Reflection positivity for the trace. -/
theorem base_pos [Nonempty M] [IsProbabilityMeasure P] (h : Limit R ν β P) (a : Axis)
    {F : C(Cell → G,Matrix M M ℂ)} (hF : F ∈ base a) :
    0 ≤ ((mean M P).map (star (pull (flip a) F) * F)).re := by
  classical
  obtain ⟨s,up,use⟩ := hF
  have cr := along_cont (G := G) a
  have ce (i j : M) : Continuous fun x => F x i j := F.continuous.matrix_elem i j
  have pos (φ : ℂ → ℝ) (cφ : Continuous φ) (i j : M) :
      0 ≤ ∫ x, φ (F (reflectAlong a x) i j) * φ (F x i j) ∂P :=
    h.along_positive a (s := s) (F := ⟨fun x => φ (F x i j),cφ.comp (ce i j)⟩) up fun x y k => by
      change φ (F x i j) = φ (F y i j)
      rw [use x y k]
  have int (φ : ℂ → ℝ) (cφ : Continuous φ) (i j : M) :
      Integrable (fun x => φ (F (reflectAlong a x) i j) * φ (F x i j)) P :=
    TraceMatrix.cont_int P ((cφ.comp ((ce i j).comp cr)).mul (cφ.comp (ce i j)))
  have t := mean_trace (μ := P) (star (pull (flip a) F) * F)
  rw [State.trace_map] at t
  rw [t]
  have e (x : Cell → G) : ((star (pull (flip a) F) * F) x).trace.re =
      ∑ j, ∑ i, ((F (reflectAlong a x) i j).re * (F x i j).re +
        (F (reflectAlong a x) i j).im * (F x i j).im) := by
    change ((F (reflectAlong a x))ᴴ * F x).trace.re = _
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    simp
  simp only [e]
  rw [integral_div]
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  have int2 (i j : M) : Integrable (fun x => (F (reflectAlong a x) i j).re * (F x i j).re +
      (F (reflectAlong a x) i j).im * (F x i j).im) P :=
    (int _ Complex.continuous_re i j).add (int _ Complex.continuous_im i j)
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => int2 i j]
  refine sum_nonneg fun j _ => ?_
  rw [integral_finsetSum _ fun i _ => int2 i j]
  refine sum_nonneg fun i _ => ?_
  rw [integral_add (int _ Complex.continuous_re i j) (int _ Complex.continuous_im i j)]
  exact add_nonneg (pos _ Complex.continuous_re i j) (pos _ Complex.continuous_im i j)

variable (M) in
/-- **The mirror of a limit.** The shift by one step along a, the reflection of a, and the closure of the
functions of finitely many links with x_a ≥ 0. -/
def mirror [Nonempty M] [IsProbabilityMeasure P] (h : Limit R ν β P) (a : Axis) : Mirror (mean M P) where
  σ := pull (shiftMap (unit a))
  θ := pull (flip a)
  half := (base a).topologicalClosure
  closed := (base a).isClosed_topologicalClosure
  σ_map := pull_mean (h.translate _)
  θ_map := pull_mean (h.along_law a)
  θθ F := ContinuousMap.ext fun x => congrArg F (along_along a x)
  σθ F := ContinuousMap.ext fun x => congrArg F (by
    change reflectAlong a (shift (unit a) (reflectAlong a (shift (unit a) x))) = x
    rw [← turnSlab_one a x,shift_turnSlab a 0,turnSlab_zero,along_along])
  up F hF := map_mem_closure (pull_cont _) hF fun E hE => needs_shift hE (unit a) fun e k => by
    simp only [Pi.add_apply,unit,Pi.single_eq_same]
    omega
  pos F hF := by
    have c : Continuous fun F => ((mean M P).map (star (pull (flip a) F) * F)).re :=
      Complex.continuous_re.comp ((mean M P).map.continuous.comp
        ((continuous_star.comp (pull_cont _)).mul continuous_id))
    exact closure_minimal (fun E hE => base_pos h a hE) (isClosed_le continuous_const c) hF

/-! ## Block matrices with one block -/

variable [Nonempty M] [IsProbabilityMeasure P]

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [Extra] [Nonempty M] in
theorem corner_trace (X : Matrix M M ℂ) (k : ℕ) :
    (((Matrix.fromBlocks 0 X 0 0)ᴴ * Matrix.fromBlocks 0 X 0 0 : Matrix (M ⊕ M) (M ⊕ M) ℂ)^(k+1)).trace =
      ((Xᴴ * X)^(k+1)).trace := by
  have e : ((Matrix.fromBlocks 0 X 0 0)ᴴ * Matrix.fromBlocks 0 X 0 0 : Matrix (M ⊕ M) (M ⊕ M) ℂ)^(k+1) =
      Matrix.fromBlocks 0 0 0 ((Xᴴ * X)^(k+1)) := by
    induction k with
    | zero => simp [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
    | succ k ih =>
      rw [pow_succ,ih,pow_succ _ (k+1)]
      simp [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
  rw [e]
  simp [Matrix.trace,Fintype.sum_sum_type]

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- The norm of a block matrix with one block. The normalised trace is divided by 2. -/
theorem corner_size (n : ℕ) {X : (Cell → G) → Matrix M M ℂ} (c : Continuous X) :
    size P n (fun x => (Matrix.fromBlocks 0 (X x) 0 0 : Matrix (M ⊕ M) (M ⊕ M) ℂ)) ^ 2^(n+1) =
      size P n X ^ 2^(n+1) / 2 := by
  have c' : Continuous fun x => (Matrix.fromBlocks 0 (X x) 0 0 : Matrix (M ⊕ M) (M ⊕ M) ℂ) :=
    continuous_const.matrix_fromBlocks c continuous_const continuous_const
  obtain ⟨k,hk⟩ : ∃ k, 2^n = k+1 := ⟨2^n-1,by have := Nat.one_le_two_pow (n := n); omega⟩
  rw [size_trace n c',size_trace n c,hk,← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [corner_trace,Fintype.card_sum]
  push_cast
  ring

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem size_nonneg (n : ℕ) {X : (Cell → G) → Matrix M M ℂ} (c : Continuous X) : 0 ≤ size P n X := by
  rw [show size P n X = _ from size_eq n ⟨X,c⟩]
  exact (mean M P).trace.norm_nonneg _ _

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem corner_le (n : ℕ) {X : (Cell → G) → Matrix M M ℂ} (c : Continuous X) :
    size P n (fun x => (Matrix.fromBlocks 0 (X x) 0 0 : Matrix (M ⊕ M) (M ⊕ M) ℂ)) ≤ size P n X := by
  refine Theory.TraceNorm.Trace.norm_le_of_pow (n := n) (size_nonneg n c) ?_
  rw [corner_size n c]
  have := pow_nonneg (size_nonneg (P := P) n c) (2^(n+1))
  linarith only [this]

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem le_corner (n : ℕ) {X : (Cell → G) → Matrix M M ℂ} (c : Continuous X) :
    size P n X ≤ √2 * size P n (fun x => (Matrix.fromBlocks 0 (X x) 0 0 : Matrix (M ⊕ M) (M ⊕ M) ℂ)) := by
  have c' : Continuous fun x => (Matrix.fromBlocks 0 (X x) 0 0 : Matrix (M ⊕ M) (M ⊕ M) ℂ) :=
    continuous_const.matrix_fromBlocks c continuous_const continuous_const
  refine Theory.TraceNorm.Trace.norm_le_of_pow (n := n)
    (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg n c')) ?_
  rw [mul_pow,corner_size n c]
  have p := pow_nonneg (size_nonneg (P := P) n c) (2^(n+1))
  have q : (2:ℝ) ≤ √2^2^(n+1) := by
    rw [pow_succ',pow_mul,Real.sq_sqrt zero_le_two]
    exact le_self_pow₀ one_le_two (by positivity)
  have r := mul_le_mul_of_nonneg_right q (div_nonneg p zero_le_two)
  linarith only [r]

/-! ## The sum as a walk of block matrices -/

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Group G] in
theorem rise_first (a : Axis) (u : (Cell → G) → Uni N) (t : ℕ) (x : Cell → G) :
    rise a u (t+1) x = u x * rise a u t (shift (unit a) x) := by
  induction t with
  | zero => rw [rise,rise,rise,zero_smul,shift_none,one_mul,mul_one]
  | succ t ih => rw [rise,ih,rise,shift_succ,mul_assoc]

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Group G] in
theorem total_first (a : Axis) (u v : (Cell → G) → Uni N) (m : (Cell → G) → Matrix N N ℂ) (T : ℕ)
    (x : Cell → G) : total a u v m (T+1) x = m x + (u x : Matrix N N ℂ) * total a u v m T (shift (unit a) x) *
      (v x : Matrix N N ℂ)ᴴ := by
  rw [total,sum_range_succ',add_comm]
  congr 1
  · rw [rise,rise,zero_smul,shift_none,Submonoid.coe_one,Matrix.conjTranspose_one,Matrix.one_mul,
      Matrix.mul_one]
  · rw [total,Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [rise_first,rise_first,shift_succ,Submonoid.coe_mul,Submonoid.coe_mul,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- The two transports as one block matrix. -/
def pair {u v : (Cell → G) → Uni N} (cu : Continuous u) (cv : Continuous v) :
    C(Cell → G,Matrix (N ⊕ N) (N ⊕ N) ℂ) where
  toFun x := Matrix.fromBlocks (u x) 0 0 (v x)
  continuous_toFun := (continuous_subtypeVal.comp cu).matrix_fromBlocks continuous_const continuous_const
    (continuous_subtypeVal.comp cv)

/-- A matrix function as the upper right block. -/
def corner {m : (Cell → G) → Matrix N N ℂ} (cm : Continuous m) : C(Cell → G,Matrix (N ⊕ N) (N ⊕ N) ℂ) where
  toFun x := Matrix.fromBlocks 0 (m x) 0 0
  continuous_toFun := continuous_const.matrix_fromBlocks cm continuous_const continuous_const

omit [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The sum is the upper right block of a walk. -/
theorem walk_corner (a : Axis) {u v : (Cell → G) → Uni N} (cu : Continuous u) (cv : Continuous v)
    {m : (Cell → G) → Matrix N N ℂ} (cm : Continuous m) (T : ℕ) (x : Cell → G) :
    walk (pull (shiftMap (unit a))) (pair cu cv) (pair cu cv) (corner cm) T x =
      Matrix.fromBlocks 0 (total a u v m T x) 0 0 := by
  induction T generalizing x with
  | zero =>
    rw [total,range_zero,sum_empty,Matrix.fromBlocks_zero]
    rfl
  | succ T ih =>
    have k := ih (shift (unit a) x)
    change Matrix.fromBlocks 0 (m x) 0 0 + Matrix.fromBlocks (u x : Matrix N N ℂ) 0 0 (v x : Matrix N N ℂ) *
      walk (pull (shiftMap (unit a))) (pair cu cv) (pair cu cv) (corner cm) T (shift (unit a) x) *
      (Matrix.fromBlocks (u x : Matrix N N ℂ) 0 0 (v x : Matrix N N ℂ))ᴴ = _
    rw [k,total_first]
    simp [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add]

theorem pair_odd [Nonempty N] (h : Limit R ν β P) {a : Axis} {u v : (Cell → G) → Uni N}
    (hu : Rail a u) (hv : Rail a v) {m : (Cell → G) → Matrix N N ℂ} (cm : Continuous m)
    (slab : Needs (InSlab a 1) m)
    (turn : ∀ x, m (turnSlab a 1 x) = -((u x : Matrix N N ℂ)ᴴ * m x * (v x : Matrix N N ℂ))) :
    (mirror (N ⊕ N) h a).Odd (pair hu.cont hv.cont) (corner cm) where
  hu := subset_closure (needs_mono (needs_two hu.slab hv.slab fun g k =>
    (Matrix.fromBlocks (g : Matrix N N ℂ) 0 0 (k : Matrix N N ℂ))) fun _ k => k.1)
  uu := ContinuousMap.ext fun x => by
    change (Matrix.fromBlocks (u x : Matrix N N ℂ) 0 0 (v x : Matrix N N ℂ))ᴴ *
      Matrix.fromBlocks (u x : Matrix N N ℂ) 0 0 (v x : Matrix N N ℂ) = 1
    simp [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,star_mul_coe]
  uu' := ContinuousMap.ext fun x => by
    change Matrix.fromBlocks (u x : Matrix N N ℂ) 0 0 (v x : Matrix N N ℂ) *
      (Matrix.fromBlocks (u x : Matrix N N ℂ) 0 0 (v x : Matrix N N ℂ))ᴴ = 1
    simp [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,coe_mul_star]
  ru := ContinuousMap.ext fun x => by
    change Matrix.fromBlocks (u (reflectAlong a (shift (unit a) x)) : Matrix N N ℂ) 0 0
      (v (reflectAlong a (shift (unit a) x)) : Matrix N N ℂ) =
      (Matrix.fromBlocks (u x : Matrix N N ℂ) 0 0 (v x : Matrix N N ℂ))ᴴ
    rw [← turnSlab_one,hu.turn,hv.turn,WilsonCayley.coe_inv,WilsonCayley.coe_inv,
      Matrix.fromBlocks_conjTranspose]
    simp
  hh := subset_closure (needs_mono (needs_map slab fun X => Matrix.fromBlocks 0 X 0 0) fun _ k => k.1)
  rh := ContinuousMap.ext fun x => by
    change Matrix.fromBlocks 0 (m (reflectAlong a (shift (unit a) x))) 0 0 =
      -((Matrix.fromBlocks (u x : Matrix N N ℂ) 0 0 (v x : Matrix N N ℂ))ᴴ *
        Matrix.fromBlocks 0 (m x) 0 0 *
        Matrix.fromBlocks (u x : Matrix N N ℂ) 0 0 (v x : Matrix N N ℂ))
    rw [← turnSlab_one,turn]
    simp [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]

end

/-! ## The bounds -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- **The difference of a function on one side and its mirror image.** -/
theorem _root_.Theory.WilsonVacuum.Limit.fold_fine (h : Limit R ν β P) (a : Axis) {n : ℕ} {A : ℝ}
    {F : (Cell → G) → Matrix N N ℂ} (hF : Needs (fun e => 0 ≤ e.1 a) F) (k : Fine P n F A) :
    Fine P n (fun x => F x - F (reflectAlong a x)) ((2 - 1/2^(n+1)) * A) := by
  have := h.prob
  open scoped Matrix.Norms.L2Operator in
  let E : C(Cell → G,Matrix N N ℂ) := ⟨F,k.cont⟩
  have b := (mirror N h a).fold n (a := E) (subset_closure hF)
  have p : (1:ℝ)/2^(n+1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ one_le_two
  refine (Fine.iff_norm (k.cont.sub (k.cont.comp (along_cont a)))).mpr ?_
  exact b.trans (mul_le_mul_of_nonneg_left k.to_norm (by linarith only [p]))

/-- **The square root law** with a universal constant. -/
theorem _root_.Theory.WilsonVacuum.Limit.total_fine (h : Limit R ν β P) {a : Axis} {u v : (Cell → G) → Uni N}
    (hu : Rail a u) (hv : Rail a v) {m : (Cell → G) → Matrix N N ℂ} (slab : Needs (InSlab a 1) m)
    (turn : ∀ x, m (turnSlab a 1 x) = -((u x : Matrix N N ℂ)ᴴ * m x * (v x : Matrix N N ℂ)))
    {n : ℕ} {δ : ℝ} (k : Fine P (n+2) m δ) (T : ℕ) :
    Fine P n (total a u v m T) (10000 * √(2^(n+1) * T) * δ) := by
  have := h.prob
  open scoped Matrix.Norms.L2Operator in
  let W := walk (pull (shiftMap (unit a))) (pair hu.cont hv.cont) (pair hu.cont hv.cont) (corner k.cont) T
  have e : (W : (Cell → G) → Matrix (N ⊕ N) (N ⊕ N) ℂ) =
      fun x => Matrix.fromBlocks 0 (total a u v m T x) 0 0 :=
    funext (walk_corner a hu.cont hv.cont k.cont T)
  have c : Continuous (total a u v m T) := by
    have q := W.continuous.matrix_submatrix (Sum.inl : N → N ⊕ N) (Sum.inr : N → N ⊕ N)
    rw [e] at q
    exact q
  have b := (mirror (N ⊕ N) h a).walk_bound (pair_odd h hu hv k.cont slab turn) n T
  rw [← size_eq,← size_eq] at b
  have b1 := (le_corner (P := P) n c).trans (mul_le_mul_of_nonneg_left ((congrArg (size P n) e).ge.trans b)
    (Real.sqrt_nonneg 2))
  have b2 := (corner_le (P := P) (n+2) k.cont).trans k.le
  have r0 := Real.sqrt_nonneg (2^(n+1) * T)
  have r2 : √2 ≤ 5/3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) r0) k.nonneg,c,b1.trans ?_⟩
  calc _ ≤ √2 * (6000 * √(2^(n+1) * T) * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 (by positivity)) (Real.sqrt_nonneg 2)
    _ ≤ 5/3 * (6000 * √(2^(n+1) * T) * δ) :=
        mul_le_mul_of_nonneg_right r2 (mul_nonneg (by positivity) k.nonneg)
    _ = _ := by ring

/-- **The change of a function of one slice over T steps.** -/
theorem _root_.Theory.WilsonVacuum.Limit.climb_fine (h : Limit R ν β P) {a : Axis} {u v : (Cell → G) → Uni N}
    (hu : Rail a u) (hv : Rail a v) {f : (Cell → G) → Matrix N N ℂ} (cf : Continuous f)
    (flat : Needs (fun e => e.1 a = 0 ∧ e.2 ≠ a) f) {n : ℕ} {δ : ℝ}
    (k : Fine P (n+2) (fun x => f x - (u x : Matrix N N ℂ) * f (shift (unit a) x) * (v x : Matrix N N ℂ)ᴴ) δ)
    (T : ℕ) : Fine P n (fun x => f x - (rise a u T x : Matrix N N ℂ) * f (shift (T • unit a) x) *
      (rise a v T x : Matrix N N ℂ)ᴴ) (10000 * √(2^(n+1) * T) * δ) := by
  have _ := cf  -- not needed for the proof
  have front (y : Cell → G) : f (reflectAlong a y) = f y := by
    obtain ⟨s,hs,use⟩ := flat
    refine use _ _ fun e he => ?_
    obtain ⟨e0,ea⟩ := hs e he
    rw [reflectAlong,ite_eq_right ea,e0,neg_zero,← e0,Function.update_eq_self]
  have slab : Needs (InSlab a 1) fun x =>
      f x - (u x : Matrix N N ℂ) * f (shift (unit a) x) * (v x : Matrix N N ℂ)ᴴ := by
    have s0 : Needs (InSlab a 1) f := needs_mono flat fun e k =>
      ⟨k.1.ge,by rw [k.1]; exact_mod_cast zero_le_one,fun q => absurd q k.2⟩
    have s1 : Needs (InSlab a 1) fun x => f (shift (unit a) x) := needs_shift flat (unit a) fun e k => by
      have c : ((e.1 + unit a,e.2) : Cell).1 a = 1 := by simp [unit,k.1]
      exact ⟨by rw [c]; exact zero_le_one,by rw [c]; simp,fun q => absurd q k.2⟩
    exact needs_two s0 (needs_two (needs_two hu.slab s1 fun g X => (g : Matrix N N ℂ) * X) hv.slab
      fun X g => X * (g : Matrix N N ℂ)ᴴ) fun X Y => X - Y
  refine (h.total_fine hu hv slab (fun x => ?_) k T).of_eq fun x => ?_
  · rw [shift_turnSlab a 0,turnSlab_zero,front,hu.turn,hv.turn,turnSlab_one,front,
      WilsonCayley.coe_inv,WilsonCayley.coe_inv,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_sub,Matrix.sub_mul,neg_sub]
    congr 1
    calc _ = ((u x : Matrix N N ℂ)ᴴ * (u x : Matrix N N ℂ)) * f (shift (unit a) x) *
          ((v x : Matrix N N ℂ)ᴴ * (v x : Matrix N N ℂ)) := by
          rw [star_mul_coe,star_mul_coe,Matrix.one_mul,Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  · -- the sum telescopes
    induction T with
    | zero =>
      rw [total,range_zero,sum_empty,rise,rise,zero_smul,shift_none,Submonoid.coe_one,
        Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,sub_self]
    | succ T ih =>
      rw [show total a u v _ (T+1) x = total a u v _ T x + _ from sum_range_succ _ _,← ih,
        rise,rise,Submonoid.coe_mul,Submonoid.coe_mul,
        Matrix.conjTranspose_mul,Matrix.mul_sub,Matrix.sub_mul,
        show shift (unit a) (shift (T • unit a) x) = shift ((T+1) • unit a) x by
          rw [WilsonCarrier.shift_add,succ_nsmul']]
      simp only [Matrix.mul_assoc]
      abel

end
end
end Theory.WilsonOneSide
