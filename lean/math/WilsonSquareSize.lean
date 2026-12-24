import math.WilsonSquares

/-!
# The size of the plaquettes of the lines

If the lines of type a in two slices differ by at most U in L^q and the two families `twist` and `hub`
by at most δ, then the plaquettes of the symmetric lines are at most 3U + 4δ and those of the lines of
type a at most 7U + 8δ.
-/

set_option autoImplicit false

namespace Theory.WilsonSquares
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonFat Theory.WilsonTwist Theory.WilsonBend
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

theorem square_nonneg {ℓ : ℤ} {g : Axis → (Axis → ℤ) → Uni N} {X : Axis → ℤ} {c c' : Axis} :
    0 ≤ square ℓ g X c c' := norm_nonneg _

theorem smear_nonneg {a c : Axis} {m j : ℕ} {y : Cell → Uni N} {X : Axis → ℤ} :
    0 ≤ smear a c m j y X := norm_nonneg _

end

variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {m j q : ℕ} {U δ : ℝ}

/-- The bounds at the level j in L^q. -/
structure Close (R : Colour G N) (P : Measure (Cell → G)) (m j q : ℕ) (U δ : ℝ) : Prop where
  drags : ∀ a c, c ≠ a → ∀ s : ℤ, |s| ≤ wide m ^ j → Small P q (fun x => drag a c m j (field R x) 0 s) U
  skews : ∀ a c, Small P q (fun x => skew a c m j (field R x) 0) δ

theorem small_shift (h : Limit R ν β P) {f : (Cell → Uni N) → ℝ} {A : ℝ}
    (hf : Small P q (fun x => f (field R x)) A) (X : Axis → ℤ) :
    Small P q (fun x => f (shift X (field R x))) A := hf.comp (h.translate X)

variable (h : Limit R ν β P) (k : Close R P m j q U δ)
include h k

theorem Close.drag {a c : Axis} (hc : c ≠ a) {s : ℤ} (hs : |s| ≤ wide m ^ j) (X : Axis → ℤ) :
    Small P q (fun x => drag a c m j (field R x) X s) U :=
  (small_shift h (f := fun y => WilsonSquares.drag a c m j y 0 s) (k.drags a c hc s hs) X).of_eq
    fun x => by simp only [WilsonSquares.drag,cord_shift,poles_shift,zero_add,add_zero,add_comm _ X]

theorem Close.skew (a c : Axis) (X : Axis → ℤ) : Small P q (fun x => skew a c m j (field R x) X) δ :=
  (small_shift h (f := fun y => WilsonSquares.skew a c m j y 0) (k.skews a c) X).of_eq fun x => by
    simp only [WilsonSquares.skew,(twist_beam a m j c).move,(hub_beam m j c).move,zero_add]

theorem Close.smear (hq : 1 ≤ q) {a c : Axis} (hc : c ≠ a) (X : Axis → ℤ) :
    Small P q (fun x => smear a c m j (field R x) X) U := by
  have := h.prob
  have p0 : 0 < wide m ^ j := pow_pos (wide_pos m) j
  have U0 : 0 ≤ U := (k.drags a c hc 0 (by rw [abs_zero]; exact p0.le)).nonneg
  have s := Small.expect hq U0 (s := stretch m j) fun s hs => k.drag h hc (s := s) (by
    have e := span_eq m j
    have n := span_nonneg m j
    rw [stretch,Finset.mem_Icc] at hs
    rw [abs_le]
    omega) X
  refine s.of_le (cont_int P ?_).aestronglyMeasurable fun x => ?_
  · exact ((continuous_subtype_val.comp ((WilsonTwistStep.frame_cont a m j X c).comp
      (field_cont R))).sub (continuous_subtype_val.comp ((cord_cont _ c m j X).comp
        (field_cont R)))).norm
  · rw [Real.norm_of_nonneg smear_nonneg]
    exact frame_cord hc

omit [IsTopologicalGroup G] [T2Space G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] k in
theorem square_cont (g : (Cell → Uni N) → Axis → (Axis → ℤ) → Uni N)
    (hg : ∀ c X, Continuous fun y => g y c X) (ℓ : ℤ) (X : Axis → ℤ) (c c' : Axis) :
    AEStronglyMeasurable (fun x => square ℓ (g (field R x)) X c c') P := by
  have := h.prob
  have l (c : Axis) (X : Axis → ℤ) := (hg c X).comp (field_cont R)
  exact (cont_int P ((continuous_subtype_val.comp ((l c X).mul (l c' _))).sub
    (continuous_subtype_val.comp ((l c' X).mul (l c _)))).norm).aestronglyMeasurable

/-- **The plaquettes of the symmetric lines.** -/
theorem Close.hubs (hq : 1 ≤ q) {c c' : Axis} (hc : c ≠ c') (X : Axis → ℤ) :
    Small P q (fun x => square (wide m ^ j) (fun c X => hub m j c (field R x) X) X c c')
      (3*U + 4*δ) := by
  have p0 : 0 < wide m ^ j := pow_pos (wide_pos m) j
  have a := (k.drag h hc.symm (s := wide m ^ j) (abs_of_pos p0).le X).add hq
    ((k.smear h hq hc.symm (X + wide m ^ j • unit c)).add hq (k.smear h hq hc.symm X))
  have b := ((k.skew h c c X).add hq (k.skew h c c' (X + wide m ^ j • unit c))).add hq
    ((k.skew h c c' X).add hq (k.skew h c c (X + wide m ^ j • unit c')))
  refine ((a.add hq b).mono (le_of_eq (by ring))).of_le
    (square_cont h (fun y c X => hub m j c y X) (fun c X => cord_cont univ c m j X) _ X c c')
      fun x => ?_
  rw [Real.norm_of_nonneg square_nonneg]
  exact hub_square

/-- **The plaquettes of the lines of type a.** -/
theorem Close.types (hq : 1 ≤ q) {a c c' : Axis} (hc : c ≠ a) (hc' : c' ≠ a) (n : c ≠ c')
    (X : Axis → ℤ) : Small P q (fun x => square (wide m ^ j)
      (fun c X => cord (others a) m j (field R x) X c) X c c') (7*U + 8*δ) := by
  have b := ((k.skew h a c X).add hq (k.skew h a c' (X + wide m ^ j • unit c))).add hq
    ((k.skew h a c' X).add hq (k.skew h a c (X + wide m ^ j • unit c')))
  have d := ((k.smear h hq hc X).add hq (k.smear h hq hc' (X + wide m ^ j • unit c))).add hq
    ((k.smear h hq hc' X).add hq (k.smear h hq hc (X + wide m ^ j • unit c')))
  refine (((k.hubs h hq n X).add hq b).add hq d |>.mono (le_of_eq (by ring))).of_le
    (square_cont h (fun y c X => cord (others a) m j y X c) (fun c X => cord_cont _ c m j X) _ X c c')
      fun x => ?_
  rw [Real.norm_of_nonneg square_nonneg]
  exact type_square

/-- The same in the form which the other modules use. -/
theorem Close.hub_bend (hq : 1 ≤ q) (v : Axis → ℤ) (c c' : Axis) :
    Small P q (fun x => bend (knits univ m j (field R x)) v c c') (3*U + 4*δ) := by
  by_cases e : c = c'
  · subst e
    obtain ⟨c0,hc0⟩ := exists_ne c
    exact (Small.zero.mono (k.hubs h hq hc0 0).nonneg).of_eq fun x => bend_self _ _ _
  · exact (k.hubs h hq e _).of_eq fun x => bend_square _ _ _ _ _ _ _

theorem Close.type_bend (hq : 1 ≤ q) (a : Axis) (v : Axis → ℤ) {c c' : Axis} (hc : c ∈ others a)
    (hc' : c' ∈ others a) :
    Small P q (fun x => bend (knits (others a) m j (field R x)) v c c') (7*U + 8*δ) := by
  by_cases e : c = c'
  · subst e
    have U0 := (k.drags a c (mem_others.mp hc) 0 (by
      rw [abs_zero]; exact (pow_pos (wide_pos m) j).le)).nonneg
    have δ0 := (k.skews a c).nonneg
    exact (Small.zero.mono (by positivity)).of_eq fun x => bend_self _ _ _
  · exact (k.types h hq (mem_others.mp hc) (mem_others.mp hc') e _).of_eq
      fun x => bend_square _ _ _ _ _ _ _

end
end Theory.WilsonSquares
