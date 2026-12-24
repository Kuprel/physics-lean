import math.WilsonCarrier
import math.WilsonSize

/-!
# The mean square of a walk

By reflection positivity the mean square of 2n steps of a transported current is at most twice the
mean square of n steps (`walk_even`). So the mean square of n steps grows at most linearly in n
(`walk_square`), as for independent steps.
-/

set_option autoImplicit false

namespace Theory.WilsonBinary
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonField Theory.WilsonSize
open Theory.WilsonCarrier
open scoped InnerProductSpace
noncomputable section

section
variable {X E : Type*} [MeasurableSpace X] {P : Measure X} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A change of variables. -/
theorem mean_comp {T : X → X} (hT : MeasurePreserving T P P) {f : X → E}
    (cf : AEStronglyMeasurable f P) : ∫ x, f (T x) ∂P = ∫ x, f x ∂P := by
  have e := integral_map hT.measurable.aemeasurable (f := f) (by rwa [hT.map_eq])
  rw [hT.map_eq] at e
  exact e.symm

end

section
variable [Extra] {G N E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {a : Axis} {A : (Cell → G) → E ≃ₗᵢ[ℝ] E} {m : (Cell → G) → E}

/-- Reflection positivity for functions with values in a Euclidean space. -/
theorem positive [FiniteDimensional ℝ E] (h : Limit R ν β P) (a : Axis) {F : (Cell → G) → E}
    (cF : Continuous F) (hF : Needs (fun e => 0 ≤ e.1 a) F) :
    0 ≤ ∫ x, ⟪F (reflectAlong a x),F x⟫_ℝ ∂P := by
  have := h.prob
  obtain ⟨s,up,use⟩ := hF
  let b := stdOrthonormalBasis ℝ E
  have e (x : Cell → G) : ⟪F (reflectAlong a x),F x⟫_ℝ =
      ∑ i, ⟪b i,F (reflectAlong a x)⟫_ℝ * ⟪b i,F x⟫_ℝ := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  have cr := along_cont (G := G) a
  simp only [e]
  rw [integral_finsetSum _ fun i _ => cont_int P (by fun_prop)]
  refine Finset.sum_nonneg fun i _ => ?_
  exact h.along_positive a (s := s) (F := ⟨fun x => ⟪b i,F x⟫_ℝ,by fun_prop⟩) up fun x y k => by
    change ⟪b i,F x⟫_ℝ = ⟪b i,F y⟫_ℝ
    rw [use x y k]

/-- **Twice as many steps.** -/
theorem walk_even [FiniteDimensional ℝ E] (h : Limit R ν β P) (c : Cocycle a A m) {n : ℕ} {B : ℝ}
    (s : Small P 2 (walk a A m n) B) : Small P 2 (walk a A m (n+n)) (√2 * B) := by
  have := h.prob
  have cr := along_cont (G := G) a
  let W := walk a A m n
  have cW : Continuous W := c.walk_cont n
  obtain ⟨B0,_,_,bW⟩ := (Small.iff_integral (by norm_num)).mp s
  have cD : Continuous (walk a A m (n+n)) := c.walk_cont _
  refine (Small.iff_integral (by norm_num)).mpr ⟨by positivity,(cont_int P cD).aestronglyMeasurable,
    cont_int P (by fun_prop),?_⟩
  have i1 : Integrable (fun x => ‖W x‖^2) P := cont_int P (by fun_prop)
  have i2 : Integrable (fun x => ‖W (reflectAlong a x)‖^2) P := cont_int P (by fun_prop)
  have i3 : Integrable (fun x => ⟪W (reflectAlong a x),W x⟫_ℝ) P := cont_int P (by fun_prop)
  have t : ∫ x, ‖W (reflectAlong a x)‖^2 ∂P = ∫ x, ‖W x‖^2 ∂P :=
    mean_comp (h.along_law a) i1.aestronglyMeasurable
  have p := positive h a cW (c.walk_needs n)
  calc ∫ x, ‖walk a A m (n+n) x‖^2 ∂P
      = ∫ x, ‖W (shift (n • unit a) x) - W (reflectAlong a (shift (n • unit a) x))‖^2 ∂P := by
        simp only [c.walk_double]
        rfl
    _ = ∫ x, ‖W x - W (reflectAlong a x)‖^2 ∂P :=
        mean_comp (f := fun x => ‖W x - W (reflectAlong a x)‖^2) (h.translate _)
          (cont_int P (by fun_prop)).aestronglyMeasurable
    _ = ∫ x, (‖W x‖^2 + ‖W (reflectAlong a x)‖^2 - 2 * ⟪W (reflectAlong a x),W x⟫_ℝ) ∂P := by
        congr 1
        funext x
        rw [norm_sub_sq_real,real_inner_comm]
        ring
    _ = 2 * ∫ x, ‖W x‖^2 ∂P - 2 * ∫ x, ⟪W (reflectAlong a x),W x⟫_ℝ ∂P := by
        have e1 := integral_sub (i1.add i2) (i3.const_mul 2)
        have e2 := integral_add i1 i2
        simp only [Pi.add_apply] at e1
        rw [e1,e2,t,integral_const_mul]
        ring
    _ ≤ 2 * B^2 := by linarith only [p,bW]
    _ = (√2 * B)^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num)]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace G] in
theorem walk_one (x : Cell → G) : walk a A m 1 x = m x := by
  rw [walk,walk,map_zero,add_zero]

/-- One more step. -/
theorem walk_more (h : Limit R ν β P) (c : Cocycle a A m) {n q : ℕ} (hq : 1 ≤ q) {B D : ℝ}
    (s : Small P q (walk a A m n) B) (t : Small P q m D) : Small P q (walk a A m (n+1)) (D+B) := by
  have := h.prob
  have ct : Continuous fun x => (A x).symm (walk a A m n (shift (unit a) x)) :=
    c.contA'.comp (continuous_id.prodMk ((c.walk_cont n).comp (shift_cont _)))
  refine t.add hq ((s.comp (h.translate (unit a))).of_norm_le
    (cont_int P ct).aestronglyMeasurable fun x => ?_)
  rw [LinearIsometryEquiv.norm_map]

/-- **The mean square of a walk grows linearly.** -/
theorem walk_square [FiniteDimensional ℝ E] (h : Limit R ν β P) (c : Cocycle a A m) {B : ℝ}
    (s : Small P 2 m B) (n : ℕ) : Small P 2 (walk a A m n) (4 * √n * B) := by
  have B0 := s.nonneg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (Small.zero.of_eq fun x => ?_).mono (by positivity)
    rfl
  suffices k : Small P 2 (walk a A m n) ((4 * √n - 3) * B) from
    k.mono (mul_le_mul_of_nonneg_right (by linarith only) B0)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have two : (7:ℝ)/5 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    rcases Nat.even_or_odd' n with ⟨k,hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · have e : n = 1 := by omega
      subst e
      refine (s.of_eq walk_one).mono (le_of_eq ?_)
      norm_num
    have w := walk_even h c (ih k (by omega) k0)
    have r : √2 * √k = √((k+k : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      push_cast
      ring_nf
    have r0 : 0 ≤ √((k+k : ℕ) : ℝ) := Real.sqrt_nonneg _
    rcases hk with hk | hk
    · obtain rfl : n = k+k := by omega
      refine w.mono ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ B0
      linarith only [r,two]
    · obtain rfl : n = k+k+1 := by omega
      refine (walk_more h c (by norm_num) w s).mono ?_
      have r1 : √((k+k : ℕ) : ℝ) ≤ √((k+k+1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ _)
      have e : B + √2 * ((4 * √k - 3) * B) = (1 + (4 * (√2 * √k) - 3 * √2)) * B := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ B0
      linarith only [r,two,r1]

end

end
end Theory.WilsonBinary
