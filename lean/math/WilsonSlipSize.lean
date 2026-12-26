import math.WilsonNoiseBound
import math.WilsonCocycleBox

/-!
# The size of the cost of a comparison

If each line of a field differs by at most δ in L^q from the line of another field, then the transports
along a path in a block differ by at most (D+3) m δ (`way_gap`). So the blur of level J is at most
7 W² 3^J, where W bounds the differences of the paths on the lower levels in L^(2q) (`blur_small`).
-/

set_option autoImplicit false

namespace Theory.WilsonSlip
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonKnit Theory.WilsonNoise Theory.WilsonCocycle Theory.WilsonSmear
open scoped Matrix Matrix.Norms.Frobenius Theory.WilsonPairNoise BigOperators
noncomputable section

variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {E : Finset Cell} {γ : Measure (Uni N)} [IsProbabilityMeasure γ]
  {P : Measure (Cell → G)} [IsProbabilityMeasure P] {A : Finset Axis} {m q : ℕ}

section
variable {x x' : (E → Uni N) × (Cell → G) → Cell → Uni N} {δ : ℝ}

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- The difference of two products of unitary matrices. -/
theorem mul_gap (hq : 1 ≤ q) {u v u' v' : (E → Uni N) × (Cell → G) → Uni N} (cu : Continuous u)
    (cv : Continuous v) (cu' : Continuous u') (cv' : Continuous v') {a b : ℝ}
    (h : Small (stage γ E P) q (fun ω => (u ω : Matrix N N ℂ) - (u' ω : Matrix N N ℂ)) a)
    (k : Small (stage γ E P) q (fun ω => (v ω : Matrix N N ℂ) - (v' ω : Matrix N N ℂ)) b) :
    Small (stage γ E P) q (fun ω => ((u ω * v ω : Uni N) : Matrix N N ℂ) - (u' ω * v' ω : Uni N))
      (a+b) :=
  (h.norm.add hq k.norm).of_le (cont_strong ((continuous_subtypeVal.comp (cu.mul cv)).sub
    (continuous_subtypeVal.comp (cu'.mul cv')))) fun _ => norm_mul_sub_mul _ _ _ _

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem leg_gap (hq : 1 ≤ q) (cx : Continuous x) (cx' : Continuous x') {c : Axis}
    (h : ∀ v, Small (stage γ E P) q (fun ω => (x ω (v,c) : Matrix N N ℂ) - (x' ω (v,c) : Matrix N N ℂ)) δ)
    (v : Axis → ℤ) (n : ℕ) : Small (stage γ E P) q (fun ω => ((leg (x ω) v c n : Uni N) : Matrix N N ℂ) -
      ((leg (x' ω) v c n : Uni N) : Matrix N N ℂ)) (n*δ) := by
  induction n with
  | zero =>
    refine (Small.zero.mono (by simp)).of_eq fun ω => ?_
    rw [Nat.cast_zero,leg_zero,leg_zero,sub_self]
  | succ n ih =>
    have s := mul_gap hq ((leg_cont v c n).comp cx) ((continuous_apply (v + (n:ℤ) • unit c,c)).comp cx)
      ((leg_cont v c n).comp cx') ((continuous_apply (v + (n:ℤ) • unit c,c)).comp cx') ih (h _)
    refine (s.mono (le_of_eq (by push_cast; ring))).of_eq fun ω => ?_
    rw [Nat.cast_succ,leg_succ,leg_succ]
    rfl

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem leg_gap_int (hq : 1 ≤ q) (cx : Continuous x) (cx' : Continuous x') {c : Axis}
    (h : ∀ v, Small (stage γ E P) q (fun ω => (x ω (v,c) : Matrix N N ℂ) - (x' ω (v,c) : Matrix N N ℂ)) δ)
    (v : Axis → ℤ) {n : ℤ} {M : ℕ} (hn : |n| ≤ M) : Small (stage γ E P) q (fun ω =>
      ((leg (x ω) v c n : Uni N) : Matrix N N ℂ) - ((leg (x' ω) v c n : Uni N) : Matrix N N ℂ)) (M*δ) := by
  have δ0 := (h v).nonneg
  rcases Int.eq_nat_or_neg n with ⟨k,rfl | rfl⟩
  · rw [Nat.abs_cast] at hn
    exact (leg_gap hq cx cx' h v k).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) δ0)
  · rw [abs_neg,Nat.abs_cast] at hn
    refine ((leg_gap hq cx cx' h (v - (k:ℤ) • unit c) k).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) δ0)).of_norm_le (cont_strong
        ((continuous_subtypeVal.comp ((leg_cont v c _).comp cx)).sub
          (continuous_subtypeVal.comp ((leg_cont v c _).comp cx')))) fun ω => ?_
    rw [leg_neg,leg_neg,norm_inv_sub_inv]

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem trek_gap (hq : 1 ≤ q) (cx : Continuous x) (cx' : Continuous x')
    (h : ∀ v, ∀ c ∈ A, Small (stage γ E P) q
      (fun ω => (x ω (v,c) : Matrix N N ℂ) - (x' ω (v,c) : Matrix N N ℂ)) δ)
    (δ0 : 0 ≤ δ) {b : Axis → ℤ} (hb : b ∈ brick A m) (l : List Axis) (v : Axis → ℤ) :
    Small (stage γ E P) q (fun ω => ((trek (x ω) b l v : Uni N) : Matrix N N ℂ) -
      ((trek (x' ω) b l v : Uni N) : Matrix N N ℂ)) (l.length * (m*δ)) := by
  induction l generalizing v with
  | nil => exact (Small.zero.mono (by simp)).of_eq fun ω => by simp [trek]
  | cons c l ih =>
    have one : Small (stage γ E P) q (fun ω => ((leg (x ω) v c (b c) : Uni N) : Matrix N N ℂ) -
        ((leg (x' ω) v c (b c) : Uni N) : Matrix N N ℂ)) (m*δ) := by
      by_cases hc : c ∈ A
      · exact leg_gap_int hq cx cx' (fun v => h v c hc) v (WilsonBend.brick_abs hb c)
      · have z := mem_brick.mp hb c
        rw [ite_eq_right hc] at z
        refine (Small.zero.mono (by positivity)).of_eq fun ω => ?_
        rw [z,leg_zero,leg_zero,sub_self]
    have s := mul_gap hq ((leg_cont v c _).comp cx) ((trek_cont b l _).comp cx)
      ((leg_cont v c _).comp cx') ((trek_cont b l _).comp cx') one (ih (v + b c • unit c))
    refine (s.mono (le_of_eq (by rw [List.length_cons]; push_cast; ring))).of_eq fun ω => ?_
    rw [trek,trek]
    rfl

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- **Paths in a block.** -/
theorem way_gap (hq : 1 ≤ q) (cx : Continuous x) (cx' : Continuous x')
    (h : ∀ v, ∀ c ∈ A, Small (stage γ E P) q
      (fun ω => (x ω (v,c) : Matrix N N ℂ) - (x' ω (v,c) : Matrix N N ℂ)) δ)
    (δ0 : 0 ≤ δ) {b : Axis → ℤ} (hb : b ∈ brick A m) (v : Axis → ℤ) :
    Small (stage γ E P) q (fun ω => ((way (x ω) v b : Uni N) : Matrix N N ℂ) -
      ((way (x' ω) v b : Uni N) : Matrix N N ℂ)) ((Extra.D+3 : ℕ) * (m*δ)) := by
  have t := trek_gap hq cx cx' h δ0 hb (List.finRange _) v
  rwa [List.length_finRange] at t

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem gust_strong (cx : Continuous x) (cx' : Continuous x') (j : ℕ) (y : Axis → ℤ) :
    AEStronglyMeasurable (fun ω => gust A m (x ω) (x' ω) j y) (stage γ E P) :=
  (WilsonField.cont_int _ (gust_cont A m cx cx' j y)).aestronglyMeasurable

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- **The size of the blur.** -/
theorem blur_small (hq : 1 ≤ q) (cx : Continuous x) (cx' : Continuous x') (δ0 : 0 ≤ δ) {J : ℕ}
    (h : ∀ i < J, ∀ v, ∀ c ∈ A, Small (stage γ E P) (2*q) (fun ω =>
      (follow A m (x ω) (x' ω) i (v,c) : Matrix N N ℂ) - (knits A m i (x' ω) (v,c) : Matrix N N ℂ)) δ)
    (y : Axis → ℤ) : Small (stage γ E P) q (fun ω => blur A m (x ω) (x' ω) J y)
      (13*((3^J-1)/2) * ((Extra.D+3 : ℕ) * (m*δ))^2) := by
  induction J generalizing y with
  | zero => exact (Small.zero.mono (by simp)).of_eq fun _ => rfl
  | succ j ih =>
    set W : ℝ := ((Extra.D+3 : ℕ) * (m*δ))^2 with hW
    have W0 : 0 ≤ W := sq_nonneg _
    have i1 := ih fun i hi => h i (hi.trans (Nat.lt_succ_self j))
    have g : Small (stage γ E P) q (fun ω => gust A m (x ω) (x' ω) j y) W :=
      Small.expect hq W0 fun b hb => ((way_gap (by omega) (follow_cont A m cx cx' j)
        ((knits_cont A m j).comp cx') (h j (Nat.lt_succ_self j)) δ0 hb (wide m • y)).sq.of_eq
          fun _ => rfl)
    have a := ((i1 (wide m • y)).const_mul zero_le_two).add hq
      (Small.expect hq (i1 0).nonneg fun b (_ : b ∈ brick A m) => i1 (wide m • y + b))
    refine ((a.add hq (g.const_mul (by norm_num : (0:ℝ) ≤ 13))).mono (le_of_eq ?_)).of_eq fun _ => rfl
    rw [pow_succ]
    ring

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- **The size of the cost.** -/
theorem cost_small (hq : 1 ≤ q) (cx : Continuous x) (cx' : Continuous x') (δ0 : 0 ≤ δ) {J : ℕ} {η : ℝ}
    (h : ∀ i < J, ∀ v, ∀ c ∈ A, Small (stage γ E P) (2*q) (fun ω =>
      (follow A m (x ω) (x' ω) i (v,c) : Matrix N N ℂ) - (knits A m i (x' ω) (v,c) : Matrix N N ℂ)) δ)
    {c : Axis} (top : Small (stage γ E P) q (fun ω =>
      (follow A m (x ω) (x' ω) J (0,c) : Matrix N N ℂ) - (knits A m J (x' ω) (0,c) : Matrix N N ℂ)) η) :
    Small (stage γ E P) q (fun ω => cost A m J c (x ω) (x' ω))
      (η + 13 * 3^J * ((Extra.D+3 : ℕ) * (m*δ))^2) := by
  have a := (top.norm.add hq (blur_small hq cx cx' δ0 h 0)).add hq (blur_small hq cx cx' δ0 h (unit c))
  refine (a.mono ?_).of_eq fun _ => rfl
  have W0 : 0 ≤ ((Extra.D+3 : ℕ) * (m*δ))^2 := sq_nonneg _
  linarith only [W0]

end

end
end Theory.WilsonSlip
