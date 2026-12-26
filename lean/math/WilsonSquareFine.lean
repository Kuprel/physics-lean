import math.WilsonFineLine
import math.WilsonSquareSize
/-!
# The size of the plaquettes of the lines, in the normalised norms

If the lines of type a in two slices differ by at most U in the norm of level n and the two families `twist` and `hub` by at
most δ, then the plaquettes of the symmetric lines are at most 3U + 4δ and those of the lines of type a at most 7U + 8δ.
The estimates for a single field (`hub_quad`, `type_quad`) use only the triangle inequality and the invariance under unitary
factors, so they hold in each norm.
-/

set_option autoImplicit false

namespace Theory.WilsonSquareFine
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonField Theory.WilsonMesh Theory.WilsonKnit Theory.WilsonFat Theory.WilsonTwist
open Theory.WilsonSize Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonBendLevel Theory.WilsonFineLine
open scoped Matrix BigOperators
noncomputable section

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- The distance from 1 of a plaquette of lines g of length ℓ, in the norm of level n. -/
def quad (n : ℕ) (ℓ : ℤ) (g : Axis → (Axis → ℤ) → Uni N) (X : Axis → ℤ) (c c' : Axis) : ℝ :=
  level n (((g c X * g c' (X + ℓ • unit c) : Uni N) : Matrix N N ℂ) -
    ((g c' X * g c (X + ℓ • unit c') : Uni N) : Matrix N N ℂ))

/-- The difference of `frame a` and the lines of type a at one line. -/
def fray (n : ℕ) (a c : Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) : ℝ :=
  level n ((frame a m j y X c : Matrix N N ℂ) - (cord (others a) m j y X c : Matrix N N ℂ))

theorem curl_quad (n : ℕ) (A : Finset Axis) (m j : ℕ) (y : Cell → Uni N) (v : Axis → ℤ) (c c' : Axis) :
    level n (plaq (knits A m j y) v c c') =
      quad n (wide m ^ j) (fun c X => cord A m j y X c) (wide m ^ j • v) c c' := by
  have k (w : Axis → ℤ) (c : Axis) : knits A m j y (w,c) = cord A m j y (wide m ^ j • w) c := by
    have := knits_cord A m j y 0 c w
    rwa [shift_zero,zero_add] at this
  rw [plaq,k,k,k,k,quad,smul_add,smul_add]

variable [Nonempty N] {n : ℕ} {ℓ : ℤ} {g g' : Axis → (Axis → ℤ) → Uni N} {X : Axis → ℤ} {c c' : Axis}

theorem quad_change : quad n ℓ g X c c' ≤ quad n ℓ g' X c c' +
    (level n ((g c X : Matrix N N ℂ) - (g' c X : Matrix N N ℂ)) +
      level n ((g c' (X + ℓ • unit c) : Matrix N N ℂ) - (g' c' (X + ℓ • unit c) : Matrix N N ℂ)) +
      (level n ((g c' X : Matrix N N ℂ) - (g' c' X : Matrix N N ℂ)) +
        level n ((g c (X + ℓ • unit c') : Matrix N N ℂ) - (g' c (X + ℓ • unit c') : Matrix N N ℂ)))) := by
  have a := level_mul_sub_mul n (g c X) (g c' (X + ℓ • unit c)) (g' c X) (g' c' (X + ℓ • unit c))
  have b := level_mul_sub_mul n (g' c' X) (g' c (X + ℓ • unit c')) (g c' X) (g c (X + ℓ • unit c'))
  rw [level_sub_rev n (g' c' X : Matrix N N ℂ),level_sub_rev n (g' c (X + ℓ • unit c') : Matrix N N ℂ)] at b
  have t := gap_tri n (g c X * g c' (X + ℓ • unit c)) (g' c X * g' c' (X + ℓ • unit c))
    (g c' X * g c (X + ℓ • unit c'))
  have t' := gap_tri n (g' c X * g' c' (X + ℓ • unit c)) (g' c' X * g' c (X + ℓ • unit c'))
    (g c' X * g c (X + ℓ • unit c'))
  unfold quad
  linarith only [a,b,t,t']

theorem quad_gauge (h : (Axis → ℤ) → Uni N) :
    quad n ℓ (fun c Y => (h Y)⁻¹ * g c Y * h (Y + ℓ • unit c)) X c c' = quad n ℓ g X c c' := by
  have e : X + ℓ • unit c' + ℓ • unit c = X + ℓ • unit c + ℓ • unit c' := by abel
  have a : (h X)⁻¹ * g c X * h (X + ℓ • unit c) * ((h (X + ℓ • unit c))⁻¹ * g c' (X + ℓ • unit c) *
      h (X + ℓ • unit c + ℓ • unit c')) =
      (h X)⁻¹ * (g c X * g c' (X + ℓ • unit c)) * h (X + ℓ • unit c + ℓ • unit c') := by group
  have b : (h X)⁻¹ * g c' X * h (X + ℓ • unit c') * ((h (X + ℓ • unit c'))⁻¹ *
      g c (X + ℓ • unit c') * h (X + ℓ • unit c' + ℓ • unit c)) =
      (h X)⁻¹ * (g c' X * g c (X + ℓ • unit c')) * h (X + ℓ • unit c + ℓ • unit c') := by
    rw [e]
    group
  simp only [quad]
  rw [a,b,gap_right n,gap_left n]

variable {a : Axis} {m j : ℕ} {y : Cell → Uni N}

/-- The lines `frame a` are averages of lines of type a. -/
theorem fray_le (hc : c ≠ a) : fray n a c m j y X ≤ 𝔼 s ∈ stretch m j, level n (dragged a c m j y X s) := by
  have k := level_mid_sub n (s := stretch m j) (o := 0) (u := fun s => poles a m j y X s *
    cord (others a) m j y (X + s • unit a) c * (poles a m j y (X + wide m ^ j • unit c) s)⁻¹)
  have z : poles a m j y X 0 * cord (others a) m j y (X + (0:ℤ) • unit a) c *
      (poles a m j y (X + wide m ^ j • unit c) 0)⁻¹ = cord (others a) m j y X c := by
    rw [poles_zero,poles_zero,zero_smul,add_zero,one_mul,inv_one,mul_one]
  simp only [z] at k
  rw [fray,frame,ite_eq_right hc]
  refine k.trans (le_of_eq (expect_congr rfl fun s _ => ?_))
  rw [level_sub_rev,dragged]

/-- The plaquettes of `frame a` in the planes which contain the axis a. -/
theorem frame_quad : quad n (wide m ^ j) (fun c X => frame a m j y X c) X a c ≤
    level n (dragged a c m j y X (wide m ^ j)) +
      (fray n a c m j y (X + wide m ^ j • unit a) + fray n a c m j y X) := by
  let ℓ := wide m ^ j
  let p := poles a m j y X ℓ
  let p' := poles a m j y (X + ℓ • unit c) ℓ
  let F := frame a m j y X c
  let F' := frame a m j y (X + ℓ • unit a) c
  let K := cord (others a) m j y X c
  let K' := cord (others a) m j y (X + ℓ • unit a) c
  have e (Y : Axis → ℤ) : frame a m j y Y a = poles a m j y Y ℓ := ite_eq_left rfl
  have t1 := gap_tri n (p * F') (p * K') (F * p')
  have t2 := gap_tri n (p * K') (K * p') (F * p')
  have d1 : level n (((p * F' : Uni N) : Matrix N N ℂ) - ((p * K' : Uni N) : Matrix N N ℂ)) =
      fray n a c m j y (X + wide m ^ j • unit a) := gap_left n _ _ _
  have d2 : level n (((K * p' : Uni N) : Matrix N N ℂ) - ((F * p' : Uni N) : Matrix N N ℂ)) =
      fray n a c m j y X := by
    rw [gap_right n,level_sub_rev]
    rfl
  have d3 : level n (((p * K' : Uni N) : Matrix N N ℂ) - ((K * p' : Uni N) : Matrix N N ℂ)) =
      level n (dragged a c m j y X (wide m ^ j)) := by
    have := gap_right n p' (p * K' * p'⁻¹) K
    rw [inv_mul_cancel_right] at this
    rw [this,level_sub_rev]
    rfl
  simp only [quad,e]
  change level n (((p * F' : Uni N) : Matrix N N ℂ) - ((F * p' : Uni N) : Matrix N N ℂ)) ≤ _
  linarith only [t1,t2,d1,d2,d3]

/-! ## The three families -/

theorem quad_twist (a : Axis) : quad n (wide m ^ j) (fun c X => twist a m j c y X) X c c' =
    quad n (wide m ^ j) (fun c X => frame a m j y X c) X c c' := quad_gauge (spin a m j y)

/-- The plaquettes of the symmetric lines. -/
theorem hub_quad : quad n (wide m ^ j) (fun c X => hub m j c y X) X c c' ≤
    level n (dragged c c' m j y X (wide m ^ j)) +
      (fray n c c' m j y (X + wide m ^ j • unit c) + fray n c c' m j y X) +
      (level n (skewed c c m j y X) + level n (skewed c c' m j y (X + wide m ^ j • unit c)) +
        (level n (skewed c c' m j y X) + level n (skewed c c m j y (X + wide m ^ j • unit c')))) := by
  have a := quad_change (n := n) (ℓ := wide m ^ j) (g := fun c X => hub m j c y X)
    (g' := fun e X => twist c m j e y X) (X := X) (c := c) (c' := c')
  rw [quad_twist] at a
  have b := frame_quad (n := n) (a := c) (c := c') (m := m) (j := j) (y := y) (X := X)
  simp only [level_sub_rev n (hub m j _ y _ : Matrix N N ℂ)] at a
  unfold skewed
  linarith only [a,b]

/-- The plaquettes of the lines of type a. -/
theorem type_quad : quad n (wide m ^ j) (fun c X => cord (others a) m j y X c) X c c' ≤
    quad n (wide m ^ j) (fun c X => hub m j c y X) X c c' +
      (level n (skewed a c m j y X) + level n (skewed a c' m j y (X + wide m ^ j • unit c)) +
        (level n (skewed a c' m j y X) + level n (skewed a c m j y (X + wide m ^ j • unit c')))) +
      (fray n a c m j y X + fray n a c' m j y (X + wide m ^ j • unit c) +
        (fray n a c' m j y X + fray n a c m j y (X + wide m ^ j • unit c'))) := by
  have s := quad_change (n := n) (ℓ := wide m ^ j) (g := fun c X => cord (others a) m j y X c)
    (g' := fun c X => frame a m j y X c) (X := X) (c := c) (c' := c')
  have t := quad_change (n := n) (ℓ := wide m ^ j) (g := fun c X => twist a m j c y X)
    (g' := fun c X => hub m j c y X) (X := X) (c := c) (c' := c')
  rw [quad_twist] at t
  simp only [level_sub_rev n (cord (others a) m j y _ _ : Matrix N N ℂ)] at s
  unfold skewed fray
  linarith only [s,t]

end

/-! ## The size -/

variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
  [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)}

section
variable (h : Limit R ν β P) {m j n : ℕ} {U δ : ℝ}
include h

theorem drag_at {a c : Axis} {s : ℤ} (d : Fine P n (fun y => dragged a c m j (field R y) 0 s) U) (X : Axis → ℤ) :
    Small P (2^(n+1)) (fun y => level n (dragged a c m j (field R y) X s)) U := by
  have := h.prob
  exact (h.fine_move (F := fun y => dragged a c m j y 0 s) d X).small.of_eq fun y => by
    rw [dragged_shift,zero_add]

theorem skew_at {a c : Axis} (t : Fine P n (fun y => skewed a c m j (field R y) 0) δ) (X : Axis → ℤ) :
    Small P (2^(n+1)) (fun y => level n (skewed a c m j (field R y) X)) δ := by
  have := h.prob
  exact (h.fine_move (F := fun y => skewed a c m j y 0) t X).small.of_eq fun y => by
    rw [skewed_shift,zero_add]

variable (d : ∀ a c : Axis, c ≠ a → ∀ s : ℤ, |s| ≤ wide m ^ j →
  Fine P n (fun y => dragged a c m j (field R y) 0 s) U)
include d

theorem fray_small {a c : Axis} (hc : c ≠ a) (X : Axis → ℤ) :
    Small P (2^(n+1)) (fun y => fray n a c m j (field R y) X) U := by
  have := h.prob
  have p0 : 0 < wide m ^ j := pow_pos (wide_pos m) j
  have U0 : 0 ≤ U := (d a c hc 0 (by rw [abs_zero]; exact p0.le)).nonneg
  have s := Small.expect (exponent_pos n) U0 (s := stretch m j) fun s hs => drag_at h (d a c hc s (by
    have e := span_eq m j
    have n := span_nonneg m j
    rw [stretch,Finset.mem_Icc] at hs
    rw [abs_le]
    omega)) X
  have cont : Continuous fun y : Cell → G => (frame a m j (field R y) X c : Matrix N N ℂ) -
      (cord (others a) m j (field R y) X c : Matrix N N ℂ) :=
    (continuous_subtypeVal.comp ((WilsonTwistStep.frame_cont a m j X c).comp (field_cont R))).sub
      (continuous_subtypeVal.comp ((cord_cont _ c m j X).comp (field_cont R)))
  exact (Fine.of_small cont s fun y => fray_le hc).small

variable (t : ∀ a c : Axis, Fine P n (fun y => skewed a c m j (field R y) 0) δ)
include t

/-- The plaquettes of the symmetric lines, for two different directions. -/
theorem hub_small {c c' : Axis} (hc : c ≠ c') (X : Axis → ℤ) (F : (Cell → G) → Matrix N N ℂ) (cF : Continuous F)
    (hF : ∀ y, level n (F y) = quad n (wide m ^ j) (fun c X => hub m j c (field R y) X) X c c') :
    Fine P n F (3*U + 4*δ) := by
  have := h.prob
  have p0 : 0 < wide m ^ j := pow_pos (wide_pos m) j
  have q := exponent_pos n
  have a := (drag_at h (d c c' hc.symm (wide m ^ j) (abs_of_pos p0).le) X).add q
    ((fray_small h d hc.symm (X + wide m ^ j • unit c)).add q (fray_small h d hc.symm X))
  have b := ((skew_at h (t c c) X).add q (skew_at h (t c c') (X + wide m ^ j • unit c))).add q
    ((skew_at h (t c c') X).add q (skew_at h (t c c) (X + wide m ^ j • unit c')))
  exact Fine.of_small cF ((a.add q b).mono (le_of_eq (by ring))) fun y => (hF y).trans_le hub_quad

end

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G] [Nonempty N]
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem bound_nonneg (h : Limit R ν β P) {m j n : ℕ} {U δ : ℝ}
    (d : ∀ a c : Axis, c ≠ a → ∀ s : ℤ, |s| ≤ wide m ^ j → Fine P n (fun y => dragged a c m j (field R y) 0 s) U)
    (t : ∀ a c : Axis, Fine P n (fun y => skewed a c m j (field R y) 0) δ) (c : Axis) : 0 ≤ U ∧ 0 ≤ δ := by
  have := h.prob
  obtain ⟨a,ha⟩ := exists_ne c
  exact ⟨(d a c ha.symm 0 (by rw [abs_zero]; exact (pow_pos (wide_pos m) j).le)).nonneg,(t c c).nonneg⟩

/-- **The plaquettes of the symmetric lines.** -/
theorem _root_.Theory.WilsonVacuum.Limit.hub_fine (h : Limit R ν β P) {m j n : ℕ} {U δ : ℝ}
    (d : ∀ a c : Axis, c ≠ a → ∀ s : ℤ, |s| ≤ wide m ^ j → Fine P n (fun y => dragged a c m j (field R y) 0 s) U)
    (t : ∀ a c : Axis, Fine P n (fun y => skewed a c m j (field R y) 0) δ) (v : Axis → ℤ) (c c' : Axis) :
    Fine P n (fun y => plaq (knits univ m j (field R y)) v c c') (3*U + 4*δ) := by
  have := h.prob
  obtain ⟨U0,δ0⟩ := bound_nonneg h d t c
  by_cases e : c = c'
  · subst e
    exact (Fine.zero.mono (by positivity)).of_eq fun y => plaq_self _ _ _
  · exact hub_small h d t e (wide m ^ j • v) _ ((plaq_cont v c c').comp ((knits_cont univ m j).comp (field_cont R)))
      fun y => curl_quad n univ m j (field R y) v c c'

/-- **The plaquettes of the lines of type a.** -/
theorem _root_.Theory.WilsonVacuum.Limit.type_fine (h : Limit R ν β P) {m j n : ℕ} {U δ : ℝ}
    (d : ∀ a c : Axis, c ≠ a → ∀ s : ℤ, |s| ≤ wide m ^ j → Fine P n (fun y => dragged a c m j (field R y) 0 s) U)
    (t : ∀ a c : Axis, Fine P n (fun y => skewed a c m j (field R y) 0) δ) (a : Axis) (v : Axis → ℤ) {c c' : Axis}
    (hc : c ∈ others a) (hc' : c' ∈ others a) :
    Fine P n (fun y => plaq (knits (others a) m j (field R y)) v c c') (7*U + 8*δ) := by
  have := h.prob
  obtain ⟨U0,δ0⟩ := bound_nonneg h d t c
  by_cases e : c = c'
  · subst e
    exact (Fine.zero.mono (by positivity)).of_eq fun y => plaq_self _ _ _
  · have q := exponent_pos n
    let X := wide m ^ j • v
    have b := ((skew_at h (t a c) X).add q (skew_at h (t a c') (X + wide m ^ j • unit c))).add q
      ((skew_at h (t a c') X).add q (skew_at h (t a c) (X + wide m ^ j • unit c')))
    have f := ((fray_small h d (mem_others.mp hc) X).add q (fray_small h d (mem_others.mp hc')
      (X + wide m ^ j • unit c))).add q ((fray_small h d (mem_others.mp hc') X).add q
        (fray_small h d (mem_others.mp hc) (X + wide m ^ j • unit c')))
    refine Fine.of_small ((plaq_cont v c c').comp ((knits_cont _ m j).comp (field_cont R)))
      (((((h.hub_fine d t v c c').small.add q b).add q f)).mono (le_of_eq (by ring))) fun y => ?_
    have k := type_quad (n := n) (a := a) (c := c) (c' := c') (m := m) (j := j) (y := field R y) (X := X)
    have k1 := curl_quad n (others a) m j (field R y) v c c'
    have k2 := curl_quad n univ m j (field R y) v c c'
    exact (k1.trans_le k).trans_eq (by rw [show (fun c X => hub m j c (field R y) X) =
      fun c X => cord univ m j (field R y) X c from rfl,← k2])

end
end Theory.WilsonSquareFine
