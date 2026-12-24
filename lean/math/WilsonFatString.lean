import math.WilsonBeak
import math.WilsonThick
import math.WilsonFatStringB

/-!
# The energy of a fat string

Consider the string of length 2 B^j in the direction 0 which consists of two fat paths, and move it
by s steps in the direction 1. If the fat lines of level j hardly change over s steps, then the
string hardly changes, and so the string tension times 2 B^j s is small (`Limit.fat_string`). The
ends of the string move along the poles of level j, which lie outside of the string.
-/

set_option autoImplicit false

namespace Theory.WilsonFatString
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat Theory.WilsonBend Theory.WilsonBeak
open Theory.WilsonTension
open Theory.WilsonFrobenius
open scoped Matrix Matrix.Norms.Frobenius BigOperators InnerProductSpace
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

section
variable {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- Each of the four paths is close to a line of level j. -/
theorem _root_.Theory.WilsonVacuum.Limit.limb_small (h : Limit R ν β P) {m j : ℕ} {ε : ℝ}
    (path : Small P 2 (fun x => (beak (others 1) m 0 j (field R x) 0 : Matrix N N ℂ) -
      (cord (others 1) m j (field R x) 0 0 : Matrix N N ℂ)) ε) (Z : Axis → ℤ) (i : Fin 4) :
    Small P 2 (fun x => ‖(limb m j (field R x) Z i : Matrix N N ℂ) -
      (cord (others 1) m j (field R x) (stop m j i + Z) 0 : Matrix N N ℂ)‖) ε := by
  have right (X : Axis → ℤ) : Small P 2 (fun x =>
      ‖(beak (others 1) m 0 j (field R x) X : Matrix N N ℂ) -
        (cord (others 1) m j (field R x) X 0 : Matrix N N ℂ)‖) ε :=
    (path.comp (h.translate X)).norm.of_eq fun x => by
      rw [field_shift,beak_shift,cord_shift,zero_add]
  have left (X : Axis → ℤ) : Small P 2 (fun x => ‖(rear m j (field R x) X : Matrix N N ℂ) -
        (cord (others 1) m j (field R x) (X - wide m ^ j • unit 0) 0 : Matrix N N ℂ)‖) ε :=
    (path.comp ((h.along_law 0).comp (h.translate X))).norm.of_eq fun x => by
      rw [rear_close,Function.comp_apply,field_reflect,field_shift]
  have e0 : stop m j 0 + Z = Z - wide m ^ j • unit 0 := by
    unfold stop
    push_cast
    module
  have e1 : stop m j 1 + Z = Z := by
    unfold stop
    push_cast
    module
  have e2 : stop m j 2 + Z = Z + (2 * wide m ^ j) • unit 0 - wide m ^ j • unit 0 := by
    unfold stop
    push_cast
    module
  have e3 : stop m j 3 + Z = Z + (2 * wide m ^ j) • unit 0 := by
    unfold stop
    push_cast
    module
  let y (x : Cell → G) := field R x
  let line (x : Cell → G) (X : Axis → ℤ) : Matrix N N ℂ := cord (others 1) m j (y x) X 0
  fin_cases i
  · refine (left Z).of_eq fun x => ?_
    change ‖(rear m j (y x) Z : Matrix N N ℂ) - line x (stop m j 0 + Z)‖ = _
    rw [e0]
  · refine (right Z).of_eq fun x => ?_
    change ‖(beak (others 1) m 0 j (y x) Z : Matrix N N ℂ) - line x (stop m j 1 + Z)‖ = _
    rw [e1]
  · refine (left (Z + (2 * wide m ^ j) • unit 0)).of_eq fun x => ?_
    change ‖(rear m j (y x) (Z + (2 * wide m ^ j) • unit 0) : Matrix N N ℂ) -
      line x (stop m j 2 + Z)‖ = _
    rw [e2]
  · refine (right (Z + (2 * wide m ^ j) • unit 0)).of_eq fun x => ?_
    change ‖(beak (others 1) m 0 j (y x) (Z + (2 * wide m ^ j) • unit 0) : Matrix N N ℂ) -
      line x (stop m j 3 + Z)‖ = _
    rw [e3]

/-- Each line of level j is close to its translate, carried back along the poles. -/
theorem _root_.Theory.WilsonVacuum.Limit.move_small (h : Limit R ν β P) {m j s : ℕ} {δ : ℝ}
    (move : Small P 2 (fun x => (cord (others 1) m j (field R x) 0 0 : Matrix N N ℂ) -
      (poles 1 m j (field R x) 0 s * cord (others 1) m j (field R x) ((s:ℤ) • unit 1) 0 *
        (poles 1 m j (field R x) (wide m ^ j • unit 0) s)⁻¹ : Uni N)) δ) (i : ℕ) :
    Small P 2 (fun x => ‖(cord (others 1) m j (field R x) (stop m j i + 0) 0 : Matrix N N ℂ) -
      (poles 1 m j (field R x) (stop m j i) s *
        cord (others 1) m j (field R x) (stop m j i + (s:ℤ) • unit 1) 0 *
          (poles 1 m j (field R x) (stop m j (i+1)) s)⁻¹ : Uni N)‖) δ :=
  (move.comp (h.translate (stop m j i))).norm.of_eq fun x => by
    have e : wide m ^ j • unit 0 + stop m j i = stop m j (i+1) := by
      unfold stop
      push_cast
      module
    rw [field_shift,cord_shift,cord_shift,poles_shift,poles_shift,e,zero_add,add_zero,
      add_comm ((s:ℤ) • unit 1)]

/-- **The string is close to its translate.** -/
theorem _root_.Theory.WilsonVacuum.Limit.cable_small (h : Limit R ν β P) {m j s : ℕ} {ε δ : ℝ}
    (path : Small P 2 (fun x => (beak (others 1) m 0 j (field R x) 0 : Matrix N N ℂ) -
      (cord (others 1) m j (field R x) 0 0 : Matrix N N ℂ)) ε)
    (move : Small P 2 (fun x => (cord (others 1) m j (field R x) 0 0 : Matrix N N ℂ) -
      (poles 1 m j (field R x) 0 s * cord (others 1) m j (field R x) ((s:ℤ) • unit 1) 0 *
        (poles 1 m j (field R x) (wide m ^ j • unit 0) s)⁻¹ : Uni N)) δ) :
    Small P 2 (fun x => (cable m j (field R x) 0 : Matrix N N ℂ) -
      (detour m j s (reflectAlong 0 (field R x)) 0 * cable m j (field R x) ((s:ℤ) • unit 1) *
        (detour m j s (field R x) ((2 * wide m ^ j) • unit 0))⁻¹ : Uni N)) (8*ε + 4*δ) := by
  have := h.prob
  have a := Small.sum (s := univ) one_le_two fun i _ => h.limb_small path 0 i
  have b := Small.sum (s := univ) one_le_two fun (i : Fin 4) _ => h.move_small move i
  have c := Small.sum (s := univ) one_le_two fun i _ => h.limb_small path ((s:ℤ) • unit 1) i
  have k := ((a.add one_le_two b).add one_le_two c).mono (B := 8*ε + 4*δ) (by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring))
  refine k.of_le (cont_int P ?_).aestronglyMeasurable fun x => cable_gap m j s (field R x)
  have cy := field_cont R
  have c1 := (detour_cont m j s 0).comp ((WilsonAxial.along_cont 0).comp cy)
  have c2 := (cable_cont m j ((s:ℤ) • unit 1)).comp cy
  have c3 := (detour_cont m j s ((2 * wide m ^ j) • unit 0)).comp cy
  exact (continuous_subtype_val.comp ((cable_cont m j 0).comp cy)).sub
    (continuous_subtype_val.comp ((c1.mul c2).mul c3.inv))

end

/-- **The bound on the string tension by fat lines.** -/
theorem _root_.Theory.WilsonVacuum.Limit.fat_string {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Nonempty N] {R : Colour G N} {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} (h : Limit R ν β P)
    (hb : 0 < β) (small : 4*((Fintype.card N : ℝ)^2/β) ≤ 1) {m j s : ℕ} (hs : 1 ≤ s) {ε δ : ℝ}
    (path : Small P 2 (fun x => (beak (others 1) m 0 j (field R x) 0 : Matrix N N ℂ) -
      (cord (others 1) m j (field R x) 0 0 : Matrix N N ℂ)) ε)
    (move : Small P 2 (fun x => (cord (others 1) m j (field R x) 0 0 : Matrix N N ℂ) -
      (poles 1 m j (field R x) 0 s * cord (others 1) m j (field R x) ((s:ℤ) • unit 1) 0 *
        (poles 1 m j (field R x) (wide m ^ j • unit 0) s)⁻¹ : Uni N)) δ) :
    Fintype.card N - (8*ε + 4*δ)^2/2 ≤
      Fintype.card N * Real.exp (-(tension R P * (2 * (wide m : ℝ)^j * s))) := by
  have := h.prob
  have ap : (1 : Axis) ≠ 0 := axis10
  have p0 : 0 < wide m ^ j := pow_pos (wide_pos m) j
  obtain ⟨T,hT⟩ : ∃ T : ℕ, (T:ℤ) + 1 = 2 * wide m ^ j := ⟨(2 * wide m ^ j - 1).toNat,by
    rw [Int.toNat_of_nonneg (by omega)]
    ring⟩
  let q : Axis → ℤ := (2 * wide m ^ j) • unit 0
  have q0 : q 0 = T+1 := by simp [q,unit,hT]
  have q1 : q 1 = 0 := by simp [q,unit,ap]
  have rV := detour_rail m j s R q1
  rw [q0] at rV
  have rU := rail_mirror (detour_rail m j s R (X := 0) rfl)
  have key := h.thick_decay hb small hs (p := 0) (q := q) rfl rfl q0 q1 rU rV
    (cable_string m j R hT)
  let F (x : Cell → G) : Uni N := cable m j (field R x) 0
  let W (x : Cell → G) : Uni N := detour m j s (reflectAlong 0 (field R x)) 0 *
    cable m j (field R x) ((s:ℤ) • unit 1) * (detour m j s (field R x) q)⁻¹
  obtain ⟨_,_,i,b⟩ := (Small.iff_integral one_le_two).mp (h.cable_small path move)
  have pair (x : Cell → G) : (Matrix.trace ((F x : Matrix N N ℂ)ᴴ *
      ((detour m j s (field R (reflectAlong 0 x)) 0 : Matrix N N ℂ) *
        (cable m j (field R (shift (s • unit 1) x)) 0 : Matrix N N ℂ) *
          (detour m j s (field R x) q : Matrix N N ℂ)ᴴ))).re =
        Fintype.card N - ‖(F x : Matrix N N ℂ) - (W x : Matrix N N ℂ)‖^2 / 2 := by
    have e : (detour m j s (field R (reflectAlong 0 x)) 0 : Matrix N N ℂ) *
        (cable m j (field R (shift (s • unit 1) x)) 0 : Matrix N N ℂ) *
          (detour m j s (field R x) q : Matrix N N ℂ)ᴴ = (W x : Matrix N N ℂ) := by
      rw [field_reflect,field_shift,cable_shift,zero_add,← natCast_zsmul]
      rfl
    rw [e,← WilsonFrobenius.inner_def,norm_sub_sq_real,norm_uni_sq,norm_uni_sq]
    ring
  have size : ∫ x, ‖(F x : Matrix N N ℂ)‖^2 ∂P = Fintype.card N := by
    simp only [norm_uni_sq,integral_const,probReal_univ,one_smul]
  have mean : ∫ x, ((Fintype.card N : ℝ) -
      ‖(F x : Matrix N N ℂ) - (W x : Matrix N N ℂ)‖^2 / 2) ∂P =
        Fintype.card N - (∫ x, ‖(F x : Matrix N N ℂ) - (W x : Matrix N N ℂ)‖^2 ∂P) / 2 := by
    rw [integral_sub (integrable_const _) (i.div_const 2),integral_const,probReal_univ,one_smul,
      integral_div]
  have left := (integral_congr_ae (Filter.Eventually.of_forall pair)).trans mean
  have area : (((T+1)*s : ℕ) : ℝ) = 2 * (wide m : ℝ)^j * s := by
    have t : (T:ℝ) + 1 = 2 * (wide m : ℝ)^j := by exact_mod_cast hT
    push_cast
    rw [t]
  change _ ≤ _ * ∫ x, ‖(F x : Matrix N N ℂ)‖^2 ∂P at key
  rw [size,area,mul_comm (Real.exp _)] at key
  refine le_trans ?_ (left.symm.trans_le key)
  change ∫ x, ‖(F x : Matrix N N ℂ) - (W x : Matrix N N ℂ)‖^2 ∂P ≤ _ at b
  linarith only [b]

end
end Theory.WilsonFatString
