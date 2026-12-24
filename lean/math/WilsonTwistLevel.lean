import math.WilsonTwistNumber

/-!
# The two families of lines at all levels

`Turned` says that the lines of type a and the symmetric lines differ in L^(2k) by at most a constant
times k⁸ λ B^j. Then the plaquettes of both families are at most a constant times k³ √(λ B^j)
(`hub_level`, `type_level`). The step to the next level is in `WilsonTwistClimb`.
-/

set_option autoImplicit false

namespace Theory.WilsonSquares
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonFat Theory.WilsonKnit Theory.WilsonSlack Theory.WilsonTwist Theory.WilsonBend
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  [MeasurableSpace G]

/-- The difference of the two families at the level i is of the second order. -/
def Turned (R : Colour G N) (P : Measure (Cell → G)) (m κ : ℕ) (D ε x : ℝ) (i : ℕ) : Prop :=
  ∀ (a c : Axis) (k : ℕ), 1 ≤ k → (k:ℝ)^κ * (x * (2*m+1)^i) ≤ ε →
    Small P (2*k) (fun y => skew a c m i (field R y) 0) (D * (k^8 * (x * (2*m+1)^i)))

/-- The lines in two slices at a distance of at most B^i differ little. -/
def Dragged (R : Colour G N) (P : Measure (Cell → G)) (m κ : ℕ) (U ε x : ℝ) (i : ℕ) : Prop :=
  ∀ a c : Axis, c ≠ a → ∀ k : ℕ, 1 ≤ k → (k:ℝ)^κ * (x * (2*m+1)^i) ≤ ε → ∀ s : ℤ,
    |s| ≤ wide m ^ i → Small P (2*k) (fun y => drag a c m i (field R y) 0 s)
      (U * (k^3 * √(x * (2*m+1)^i)))

end

variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {m κ : ℕ} {U D ε x : ℝ}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace
  G] in
theorem close_level (hκ : 10 ≤ κ) (x0 : 0 ≤ x) (D0 : 0 ≤ D) (hD : D*√ε ≤ 1) {i : ℕ}
    (d : Dragged R P m κ U ε x i) (t : Turned R P m κ D ε x i) {k : ℕ} (hk : 1 ≤ k)
    (fit : (k:ℝ)^κ * (x * (2*m+1)^i) ≤ ε) : Close R P m i (2*k)
      (U * (k^3 * √(x * (2*m+1)^i))) (k^3 * √(x * (2*m+1)^i)) where
  drags a c hc s hs := d a c hc k hk fit s hs
  skews a c := (t a c k hk fit).mono
    ((skew_number hκ (by exact_mod_cast hk) (by positivity) fit).2 D0 hD)

/-- The plaquettes of the symmetric lines at the level i. -/
theorem hub_level (h : Limit R ν β P) (hκ : 10 ≤ κ) (x0 : 0 ≤ x) (D0 : 0 ≤ D) (hD : D*√ε ≤ 1) {i : ℕ}
    (d : Dragged R P m κ U ε x i) (t : Turned R P m κ D ε x i) {k : ℕ} (hk : 1 ≤ k)
    (fit : (k:ℝ)^κ * (x * (2*m+1)^i) ≤ ε) (v : Axis → ℤ) (c c' : Axis) :
    Small P (2*k) (fun y => bend (knits univ m i (field R y)) v c c')
      ((3*U+4) * (k^3 * √(x * (2*m+1)^i))) :=
  ((close_level hκ x0 D0 hD d t hk fit).hub_bend h (by omega) v c c').mono (le_of_eq (by ring))

/-- The plaquettes of the lines of type a at the level i. -/
theorem type_level (h : Limit R ν β P) (hκ : 10 ≤ κ) (x0 : 0 ≤ x) (D0 : 0 ≤ D) (hD : D*√ε ≤ 1) {i : ℕ}
    (d : Dragged R P m κ U ε x i) (t : Turned R P m κ D ε x i) :
    Theory.WilsonSlip.Tame R P m κ (7*U+8) ε x i := fun a _ hk fit v _ hc _ hc' =>
  ((close_level hκ x0 D0 hD d t hk fit).type_bend h (by omega) a v hc hc').mono (le_of_eq (by ring))

omit [IsTopologicalGroup G] [T2Space G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem skew_matrix (h : Limit R ν β P) {a c : Axis} {j q : ℕ} {δ : ℝ}
    (k : Small P q (fun x => skew a c m j (field R x) 0) δ) :
    Small P q (fun x => (twist a m j c (field R x) 0 : Matrix N N ℂ) -
      (hub m j c (field R x) 0 : Matrix N N ℂ)) δ := by
  have := h.prob
  refine k.of_norm_le (cont_int P ?_).aestronglyMeasurable fun x => (norm_norm _).ge
  exact (continuous_subtype_val.comp (((twist_beam a m j c).cont 0).comp (field_cont R))).sub
    (continuous_subtype_val.comp (((hub_beam m j c).cont 0).comp (field_cont R)))

omit [IsTopologicalGroup G] [T2Space G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem drag_matrix (h : Limit R ν β P) {a c : Axis} {j q : ℕ} {s : ℤ} {δ : ℝ}
    (k : Small P q (fun x => drag a c m j (field R x) 0 s) δ) :
    Small P q (fun x => (cord (others a) m j (field R x) 0 c : Matrix N N ℂ) -
      (poles a m j (field R x) 0 s * cord (others a) m j (field R x) (s • unit a) c *
        (poles a m j (field R x) (wide m ^ j • unit c) s)⁻¹ : Uni N)) δ := by
  have := h.prob
  refine k.of_norm_le (cont_int P ?_).aestronglyMeasurable fun x => ?_
  · exact ((continuous_subtype_val.comp (cord_cont _ c m j 0)).sub (continuous_subtype_val.comp
      (((poles_cont a m j 0 s).mul (cord_cont _ c m j _)).mul (poles_cont a m j _ s).inv))).comp
        (field_cont R)
  · rw [drag,zero_add,zero_add]
    exact (norm_norm _).ge

end
end Theory.WilsonSquares
