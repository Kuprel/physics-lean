import math.WilsonNoiseLevel
import math.WilsonSlip
import math.WilsonCocycleLevel
/-!
# The one-step bound with a constant which does not depend on the number of colours

If the plaquettes of the lines of all levels below J are small (`Tame`), then a line of level J differs from the
line in the next slice in the normalised norm of level n by at most a constant times 2^n √λ (`Limit.slip_fine`).
The constant depends only on the dimension. The exponent 2^n may be 8 times larger than the exponents for the
lower levels allow.

If each line of a field differs by at most δ from the line of another field, then the transports along a path in a
block differ by at most (D+3) m δ (`way_gap`). So the blur is of the second order in δ (`blur_small`), where δ
bounds the lines of the lower levels in the norm of level n+1. Independent noise on the links has the cost Δ,
which is bounded by `noise_fine`, and a line and the line in the next slice differ by at most 2Δ (`slip_cost`).
-/

set_option autoImplicit false

namespace Theory.WilsonSlipLevel
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh Theory.WilsonNoise Theory.WilsonSlip
open Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonFineLine
open Theory.WilsonCocycleLevel Theory.WilsonSmear Theory.WilsonFat Theory.WilsonKnit
open scoped Matrix Theory.WilsonPairNoise BigOperators
noncomputable section

/-! ## The size of the cost -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N] [Nonempty N]
  {E : Finset Cell} {γ : Measure (Uni N)} [IsProbabilityMeasure γ] {P : Measure (Cell → G)} [IsProbabilityMeasure P]
  {A : Finset Axis} {m n : ℕ} {x x' : (E → Uni N) × (Cell → G) → Cell → Uni N} {δ : ℝ}

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- The difference of two products of unitary matrices. -/
theorem mul_gap {u v u' v' : (E → Uni N) × (Cell → G) → Uni N} (cu : Continuous u) (cv : Continuous v)
    (cu' : Continuous u') (cv' : Continuous v') {a b : ℝ}
    (h : Fine (stage γ E P) n (fun ω => (u ω : Matrix N N ℂ) - (u' ω : Matrix N N ℂ)) a)
    (k : Fine (stage γ E P) n (fun ω => (v ω : Matrix N N ℂ) - (v' ω : Matrix N N ℂ)) b) :
    Fine (stage γ E P) n (fun ω => ((u ω * v ω : Uni N) : Matrix N N ℂ) - ((u' ω * v' ω : Uni N) : Matrix N N ℂ))
      (a+b) :=
  Fine.of_small ((continuous_subtypeVal.comp (cu.mul cv)).sub (continuous_subtypeVal.comp (cu'.mul cv')))
    (h.small.add (exponent_pos n) k.small) fun _ => level_mul_sub_mul _ _ _ _ _

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem leg_gap (cx : Continuous x) (cx' : Continuous x') {c : Axis}
    (h : ∀ v, Fine (stage γ E P) n (fun ω => (x ω (v,c) : Matrix N N ℂ) - (x' ω (v,c) : Matrix N N ℂ)) δ)
    (v : Axis → ℤ) (k : ℕ) : Fine (stage γ E P) n (fun ω => ((leg (x ω) v c k : Uni N) : Matrix N N ℂ) -
      ((leg (x' ω) v c k : Uni N) : Matrix N N ℂ)) (k*δ) := by
  induction k with
  | zero =>
    refine (Fine.zero.mono (by simp)).of_eq fun ω => ?_
    rw [Nat.cast_zero,leg_zero,leg_zero,sub_self]
  | succ k ih =>
    have s := mul_gap ((leg_cont v c k).comp cx) ((continuous_apply (v + (k:ℤ) • unit c,c)).comp cx)
      ((leg_cont v c k).comp cx') ((continuous_apply (v + (k:ℤ) • unit c,c)).comp cx') ih (h _)
    refine (s.mono (le_of_eq (by push_cast; ring))).of_eq fun ω => ?_
    rw [Nat.cast_succ,leg_succ,leg_succ]
    rfl

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem leg_gap_int (cx : Continuous x) (cx' : Continuous x') {c : Axis}
    (h : ∀ v, Fine (stage γ E P) n (fun ω => (x ω (v,c) : Matrix N N ℂ) - (x' ω (v,c) : Matrix N N ℂ)) δ)
    (v : Axis → ℤ) {k : ℤ} {M : ℕ} (hk : |k| ≤ M) : Fine (stage γ E P) n (fun ω =>
      ((leg (x ω) v c k : Uni N) : Matrix N N ℂ) - ((leg (x' ω) v c k : Uni N) : Matrix N N ℂ)) (M*δ) := by
  have δ0 := (h v).nonneg
  rcases Int.eq_nat_or_neg k with ⟨l,rfl | rfl⟩
  · rw [Nat.abs_cast] at hk
    exact (leg_gap cx cx' h v l).mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) δ0)
  · rw [abs_neg,Nat.abs_cast] at hk
    refine ((leg_gap cx cx' h (v - (l:ℤ) • unit c) l).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) δ0)).of_level_eq
        ((continuous_subtypeVal.comp ((leg_cont v c _).comp cx)).sub
          (continuous_subtypeVal.comp ((leg_cont v c _).comp cx'))) fun ω => ?_
    rw [leg_neg,leg_neg,level_inv_sub_inv]

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem trek_gap (cx : Continuous x) (cx' : Continuous x')
    (h : ∀ v, ∀ c ∈ A, Fine (stage γ E P) n (fun ω => (x ω (v,c) : Matrix N N ℂ) - (x' ω (v,c) : Matrix N N ℂ)) δ)
    (δ0 : 0 ≤ δ) {b : Axis → ℤ} (hb : b ∈ brick A m) (l : List Axis) (v : Axis → ℤ) :
    Fine (stage γ E P) n (fun ω => ((trek (x ω) b l v : Uni N) : Matrix N N ℂ) -
      ((trek (x' ω) b l v : Uni N) : Matrix N N ℂ)) (l.length * (m*δ)) := by
  induction l generalizing v with
  | nil => exact (Fine.zero.mono (by simp)).of_eq fun ω => by simp [trek]
  | cons c l ih =>
    have one : Fine (stage γ E P) n (fun ω => ((leg (x ω) v c (b c) : Uni N) : Matrix N N ℂ) -
        ((leg (x' ω) v c (b c) : Uni N) : Matrix N N ℂ)) (m*δ) := by
      by_cases hc : c ∈ A
      · exact leg_gap_int cx cx' (fun v => h v c hc) v (WilsonBend.brick_abs hb c)
      · have z := mem_brick.mp hb c
        rw [ite_eq_right hc] at z
        refine (Fine.zero.mono (by positivity)).of_eq fun ω => ?_
        rw [z,leg_zero,leg_zero,sub_self]
    have s := mul_gap ((leg_cont v c _).comp cx) ((trek_cont b l _).comp cx)
      ((leg_cont v c _).comp cx') ((trek_cont b l _).comp cx') one (ih (v + b c • unit c))
    refine (s.mono (le_of_eq (by rw [List.length_cons]; push_cast; ring))).of_eq fun ω => ?_
    rw [trek,trek]
    rfl

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- **Paths in a block.** -/
theorem way_gap (cx : Continuous x) (cx' : Continuous x')
    (h : ∀ v, ∀ c ∈ A, Fine (stage γ E P) n (fun ω => (x ω (v,c) : Matrix N N ℂ) - (x' ω (v,c) : Matrix N N ℂ)) δ)
    (δ0 : 0 ≤ δ) {b : Axis → ℤ} (hb : b ∈ brick A m) (v : Axis → ℤ) :
    Fine (stage γ E P) n (fun ω => ((way (x ω) v b : Uni N) : Matrix N N ℂ) -
      ((way (x' ω) v b : Uni N) : Matrix N N ℂ)) ((Extra.D+3 : ℕ) * (m*δ)) := by
  have t := trek_gap cx cx' h δ0 hb (List.finRange _) v
  rwa [List.length_finRange] at t

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- **The size of the blur.** The bound δ for the lines of the lower levels is a bound in the norm of level n+1. -/
theorem blur_small (cx : Continuous x) (cx' : Continuous x') (δ0 : 0 ≤ δ) {J : ℕ}
    (h : ∀ i < J, ∀ v, ∀ c ∈ A, Fine (stage γ E P) (n+1) (fun ω =>
      (follow A m (x ω) (x' ω) i (v,c) : Matrix N N ℂ) - (knits A m i (x' ω) (v,c) : Matrix N N ℂ)) δ)
    (y : Axis → ℤ) : Small (stage γ E P) (2^(n+1)) (fun ω => blur A m n (x ω) (x' ω) J y)
      (13*((3^J-1)/2) * ((Extra.D+3 : ℕ) * (m*δ))^2) := by
  have hq := exponent_pos n
  induction J generalizing y with
  | zero => exact (Small.zero.mono (by simp)).of_eq fun _ => rfl
  | succ j ih =>
    set W : ℝ := ((Extra.D+3 : ℕ) * (m*δ))^2 with hW
    have W0 : 0 ≤ W := sq_nonneg _
    have i1 := ih fun i hi => h i (hi.trans (Nat.lt_succ_self j))
    have g : Small (stage γ E P) (2^(n+1)) (fun ω => gust A m n (x ω) (x' ω) j y) W :=
      Small.expect hq W0 fun b hb => (way_gap (follow_cont A m cx cx' j)
        ((knits_cont A m j).comp cx') (h j (Nat.lt_succ_self j)) δ0 hb (wide m • y)).small.sq_level
    have a := ((i1 (wide m • y)).const_mul zero_le_two).add hq
      (Small.expect hq (i1 0).nonneg fun b (_ : b ∈ brick A m) => i1 (wide m • y + b))
    refine ((a.add hq (g.const_mul (by norm_num : (0:ℝ) ≤ 13))).mono (le_of_eq ?_)).of_eq fun _ => rfl
    rw [pow_succ]
    ring

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- **The size of the cost.** -/
theorem cost_small (cx : Continuous x) (cx' : Continuous x') (δ0 : 0 ≤ δ) {J : ℕ} {η : ℝ}
    (h : ∀ i < J, ∀ v, ∀ c ∈ A, Fine (stage γ E P) (n+1) (fun ω =>
      (follow A m (x ω) (x' ω) i (v,c) : Matrix N N ℂ) - (knits A m i (x' ω) (v,c) : Matrix N N ℂ)) δ)
    {c : Axis} (top : Fine (stage γ E P) n (fun ω =>
      (follow A m (x ω) (x' ω) J (0,c) : Matrix N N ℂ) - (knits A m J (x' ω) (0,c) : Matrix N N ℂ)) η) :
    Small (stage γ E P) (2^(n+1)) (fun ω => cost A m n J c (x ω) (x' ω))
      (η + 13 * 3^J * ((Extra.D+3 : ℕ) * (m*δ))^2) := by
  have hq := exponent_pos n
  have a := (top.small.add hq (blur_small cx cx' δ0 h 0)).add hq (blur_small cx cx' δ0 h (unit c))
  refine (a.mono ?_).of_eq fun _ => rfl
  have W0 : 0 ≤ ((Extra.D+3 : ℕ) * (m*δ))^2 := sq_nonneg _
  linarith only [W0]

end

/-! ## From independent noise to the next slice -/

/-- The comparison with the next slice is the comparison by the poles. -/
theorem mismatch_next [Extra] {N : Type} [Fintype N] [DecidableEq N] (a c : Axis) (m n J : ℕ) (y : Cell → Uni N) :
    mismatch (others a) m n J c y (next a y) = level n ((cord (others a) m J y 0 c : Matrix N N ℂ) -
      ((pole a m J y 0 * cord (others a) m J y (unit a) c * (pole a m J y (wide m ^ J • unit c))⁻¹ : Uni N) :
        Matrix N N ℂ)) := by
  let h : (Axis → ℤ) → Uni N := fun v => y (v,a)
  have t (z : Axis → ℤ) : ties (others a) m y (next a y) (fun _ => 1) J z =
      pole a m J y (wide m ^ J • z) * (h (wide m ^ J • z))⁻¹ := by
    have r := ties_regauge (others a) m y (shift (unit a) y) h (fun _ => 1) h J z
    have p := ties_pole a m J y 0 z
    simp only [shift_zero,zero_add,add_zero] at p
    have r1 : regauge (fun _ => 1) y = y := by
      funext e
      rw [regauge_apply,one_mul,inv_one,mul_one]
    simp only [one_mul,mul_inv_cancel,r1] at r
    change ties (others a) m y (shift (unit a) y) h J z = _ at p
    rw [← p]
    exact r
  have k : knits (others a) m J (next a y) (0,c) = h 0 * cord (others a) m J y (unit a) c *
      (h (wide m ^ J • unit c))⁻¹ := by
    have r := congrFun (knits_regauge (others a) m (shift (unit a) y) h J) (0,c)
    rw [regauge_apply] at r
    simp only [smul_zero,zero_add] at r
    exact r
  have o : cord (others a) m J y 0 c = knits (others a) m J y (0,c) := by rw [cord,shift_zero]
  rw [mismatch,t,t,k,smul_zero,o]
  congr 3
  group

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N] [Nonempty N]
  {R : Colour G N} {γ : Measure (Uni N)} [IsProbabilityMeasure γ] {P : Measure (Cell → G)} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [BorelSpace G] [IsProbabilityMeasure γ] in
theorem pair_step {a c : Axis} (hc : c ≠ a) {m n J : ℕ} (q : ℕ) (step : Steps R γ P a) :
    ∫ x, mismatch (others a) m n J c (field R x) (next a (field R x)) ^ q ∂P ≤
      2 * ∫ x, ∫ g : box a c m J → Uni N, 2^(q-1) *
        cost (others a) m n J c (dress g (field R x)) (field R x) ^ q ∂Measure.pi (fun _ => γ) ∂P := by
  have same {u u' : Cell → Uni N} (h : ∀ e ∈ box a c m J, u e = u' e) :
      Same (low (others a) m J 0) (high (others a) m J (unit c)) u u' :=
    fun e he => h e (mem_crate.mpr he)
  refine step (E := box a c m J) (fun e he => box_links hc he)
    (F := fun u v => mismatch (others a) m n J c u v ^ q)
    (H := fun w u => 2^(q-1) * cost (others a) m n J c w u ^ q) ?_ ?_ ⟨fun h u v => ?_,?_⟩
      ⟨fun h u v => ?_,?_⟩ (fun u v => pow_nonneg mismatch_nonneg _)
      (fun u v => mul_nonneg (by positivity) (pow_nonneg cost_nonneg _)) fun u v w => ?_
  · exact (mismatch_cont _ m n continuous_fst continuous_snd J c).pow q
  · exact ((cost_cont _ m n continuous_fst continuous_snd J c).pow q).const_mul _
  · simp only [mismatch_regauge]
  · intro u u' v v' hu hv
    simp only [mismatch_same (same hu) (same hv)]
  · simp only [WilsonCocycleLevel.cost_regauge]
  · intro u u' v v' hu hv
    simp only [cost_same (same hu) (same hv)]
  · exact (pow_le_pow_left₀ mismatch_nonneg mismatch_le q).trans
      ((add_pow_le cost_nonneg cost_nonneg q).trans_eq (mul_add _ _ _))

omit [IsTopologicalGroup G] [T2Space G] in
theorem pair_cost {a c : Axis} (hc : c ≠ a) {m n J q : ℕ} (hq : 1 ≤ q) {Δ : ℝ} (step : Steps R γ P a)
    (small : Small (stage γ (box a c m J) P) q
      (fun ω => cost (others a) m n J c (dress ω.1 (field R ω.2)) (field R ω.2)) Δ) :
    ∫ x, mismatch (others a) m n J c (field R x) (next a (field R x)) ^ q ∂P ≤ (2*Δ)^q := by
  obtain ⟨Δ0,_,_,s⟩ := (Small.iff_integral hq).mp small
  have cS : Continuous fun ω : (box a c m J → Uni N) × (Cell → G) =>
      2^(q-1) * cost (others a) m n J c (dress ω.1 (field R ω.2)) (field R ω.2) ^ q :=
    ((cost_cont _ m n dress_state ((field_cont R).comp continuous_snd) J c).pow q).const_mul _
  have fub := integral_prod_symm _ (WilsonField.cont_int (stage γ (box a c m J) P) cS)
  have b : ∫ ω, 2^(q-1) * cost (others a) m n J c (dress ω.1 (field R ω.2)) (field R ω.2) ^ q
      ∂stage γ (box a c m J) P ≤ 2^(q-1) * Δ^q := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((le_of_eq (integral_congr_ae
      (Filter.Eventually.of_forall fun ω => ?_))).trans s) (by positivity)
    simp only [Real.norm_of_nonneg cost_nonneg]
  refine (pair_step hc q step).trans ?_
  refine (mul_le_mul_of_nonneg_left (fub.symm.le.trans b) zero_le_two).trans_eq ?_
  obtain ⟨n,rfl⟩ : ∃ n, q = n+1 := ⟨q-1,by omega⟩
  rw [Nat.add_sub_cancel,mul_pow,pow_succ 2 n]
  ring

omit [IsTopologicalGroup G] [T2Space G] in
/-- **From the cost of independent noise to the comparison with the next slice.** -/
theorem slip_cost {a c : Axis} (hc : c ≠ a) {m n J : ℕ} {Δ : ℝ} (step : Steps R γ P a)
    (small : Small (stage γ (box a c m J) P) (2^(n+1))
      (fun ω => cost (others a) m n J c (dress ω.1 (field R ω.2)) (field R ω.2)) Δ) :
    Fine P n (hitch R a c m J) (2*Δ) := by
  have cl := level_cont n (hitch_cont (R := R) a c m J)
  refine (fine_iff_small (hitch_cont a c m J)).mpr ((Small.iff_integral (exponent_pos n)).mpr
    ⟨mul_nonneg zero_le_two small.nonneg,(WilsonField.cont_int P cl).aestronglyMeasurable,
      WilsonField.cont_int P (cl.norm.pow _),?_⟩)
  refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
    (pair_cost hc (exponent_pos n) step small)
  simp only [mismatch_next,hitch,Real.norm_of_nonneg (level_nonneg n _)]

end

/-! ## The bound -/

/-- The blur is of a higher order. -/
theorem blur_order {J : ℕ} {k x B e : ℝ} (hk : 1 ≤ k) (x0 : 0 ≤ x) (hB : 9 ≤ B) (h : k^8 * (x * B^J) ≤ e) :
    3^J * (k*√x)^2 ≤ k*√x * √e := by
  have B0 : 0 ≤ B := by linarith only [hB]
  have a : 3^J * (k*√x) ≤ √e := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (3^J * (k*√x))^2 = k^2 * (√x)^2 * (3^J)^2 := by ring
      _ = k^2 * (x * 9^J) := by
        rw [Real.sq_sqrt x0,← pow_mul,mul_comm J 2,pow_mul]
        norm_num
        ring
      _ ≤ k^8 * (x * B^J) := by
        gcongr
        norm_num
      _ ≤ e := h
  calc 3^J * (k*√x)^2 = k*√x * (3^J * (k*√x)) := by ring
    _ ≤ k*√x * √e := mul_le_mul_of_nonneg_left a (by positivity)

/-- On each lower level the exponent may be doubled. -/
theorem fit_lower {m i J n : ℕ} {ε x : ℝ} (hm : 2^40 ≤ 2*m+1) (x0 : 0 ≤ x) (hi : i < J) (h : Fit m ε x J n) :
    Fit m ε x i (n+1) := by
  refine Fit.twice hm x0 (le_trans ?_ h)
  have B1 : (1:ℝ) ≤ 2*m+1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
  have : (2*m+1 : ℝ)^(i+1) ≤ (2*m+1)^J := pow_le_pow_right₀ B1 hi
  gcongr

/-- **The one-step bound** for one axis and a general law of the noise. -/
theorem slip_axis [Extra] {m : ℕ} (hm : 2^40 ≤ 2*m+1) {C₀ : ℝ} (hC : 0 ≤ C₀) (a : Axis) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
        [Nonempty N] {R : Colour G N} {γ : Measure (Uni N)} [IsProbabilityMeasure γ]
        {P : Measure (Cell → G)} [IsProbabilityMeasure P] {x : ℝ}, 0 ≤ x → MeasurePreserving (fun g => g⁻¹) γ γ →
        (∀ n : ℕ, Fine γ n (fun g : Uni N => (g : Matrix N N ℂ) - 1) (3 * √(2^(n+1) * x))) →
        Steps R γ P a → ∀ {J : ℕ}, (∀ i < J, WilsonFineLine.Tame R P m C₀ ε x i) → ∀ {c : Axis}, c ≠ a →
        ∀ {n : ℕ}, Fit m (8^8*ε) x J n → Fine P n (hitch R a c m J) (2*(20*mob + 1) * (2^n*√x)) := by
  have cr : (crowd (others a) : ℝ) = mob := by rw [crowd_others,mob]
  obtain ⟨ε₁,p1,noise⟩ := WilsonNoiseLevel.noise_fine (others_card a) hm hC
  let W : ℝ := 13 * ((Extra.D+3 : ℕ) * (m*(40*mob)))^2
  have W0 : 0 ≤ W := by positivity
  have mob0 := mob_pos
  refine ⟨min ε₁ ((1/(1+W))^2/8^8),lt_min p1 (by positivity),?_⟩
  intro ε e0 hε G N _ _ _ _ _ _ _ _ _ _ _ R γ _ P _ x x0 hγ law step J tame c hc n fit
  have e1 : ε ≤ ε₁ := hε.trans (min_le_left _ _)
  have e2 : 8^8 * ε ≤ (1/(1+W))^2 := by
    have := hε.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity),mul_comm] at this
  have B9 : (9:ℝ) ≤ 2*m+1 := le_trans (by norm_num) (show (2:ℝ)^40 ≤ 2*m+1 by exact_mod_cast hm)
  have links : ∀ l ∈ box a c m J, l.2 ∈ others a ∧ ∀ c ∉ others a, l.1 c = 0 := fun l hl => by
    obtain ⟨h0,h1⟩ := box_links hc hl
    refine ⟨mem_others.mpr h1,fun c' h' => ?_⟩
    rw [mem_others,not_not] at h'
    rw [h',h0]
  have run (i : ℕ) (hi : i ≤ J) := noise e0 e1 (R := R) (P := P) links hγ x0 law i
    fun i' h' => tame i' (h'.trans_le hi) a
  have top : Fine (stage γ (box a c m J) P) n (fun ω =>
      (follow (others a) m (dress ω.1 (field R ω.2)) (field R ω.2) J (0,c) : Matrix N N ℂ) -
        (knits (others a) m J (field R ω.2) (0,c) : Matrix N N ℂ)) (20*mob*(2^n*√x)) := by
    have s := run J le_rfl n fit univ (0,c) (mem_others.mpr hc)
    rw [cr] at s
    exact s.of_eq fun ω => by rw [stir,part_all]
  have lower : ∀ i < J, ∀ v, ∀ c' ∈ others a, Fine (stage γ (box a c m J) P) (n+1) (fun ω =>
      (follow (others a) m (dress ω.1 (field R ω.2)) (field R ω.2) i (v,c') : Matrix N N ℂ) -
        (knits (others a) m i (field R ω.2) (v,c') : Matrix N N ℂ)) (20*mob*(2^(n+1)*√x)) := fun i hi v c' hc' => by
    have s := run i hi.le (n+1) (fit_lower hm x0 hi fit) univ (v,c') hc'
    rw [cr] at s
    exact s.of_eq fun ω => by rw [stir,part_all]
  have all := cost_small dress_state ((field_cont R).comp continuous_snd) (by positivity) lower top
  refine (slip_cost hc step all).mono ?_
  have b := blur_order (one_le_pow₀ one_le_two) x0 B9 fit
  have r : √(8^8 * ε) ≤ 1/(1+W) := Real.sqrt_le_iff.mpr ⟨by positivity,e2⟩
  have w : W * √(8^8 * ε) ≤ 1 := by
    calc W * √(8^8 * ε) ≤ W * (1/(1+W)) := mul_le_mul_of_nonneg_left r W0
      _ ≤ 1 := by
        rw [mul_one_div,div_le_one (by positivity)]
        linarith only
  have z0 : 0 ≤ (2:ℝ)^n*√x := by positivity
  have b1 := mul_le_mul_of_nonneg_left b W0
  have b2 := mul_le_mul_of_nonneg_left w z0
  have e : 13 * 3^J * ((Extra.D+3 : ℕ) * (m*(20*mob*(2^(n+1)*√x))))^2 = W * (3^J * ((2:ℝ)^n*√x)^2) := by
    simp only [W]
    rw [pow_succ]
    ring
  rw [e]
  linarith only [b1,b2]

/-- **The one-step bound.** A line of level J and the line in the next slice differ by at most C 2^n √λ, with
λ = N²/β, if the plaquettes of the lines of all lower levels are small. C depends only on the dimension. -/
theorem _root_.Theory.WilsonVacuum.Limit.slip_fine [Extra] : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 2^40 ≤ 2*m+1 →
    ∀ {C₀ : ℝ}, 0 ≤ C₀ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
        [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
        {P : Measure (Cell → G)}, Limit R ν β P → 0 < β → ∀ {J : ℕ},
        (∀ i < J, WilsonFineLine.Tame R P m C₀ ε ((Fintype.card N : ℝ)^2/β) i) →
        WilsonFineLine.Slips R P m C ε ((Fintype.card N : ℝ)^2/β) J := by
  have mob0 := mob_pos
  refine ⟨2*(20*mob + 1),by positivity,?_⟩
  intro m hm C₀ hC
  choose f f0 hf using fun a => slip_axis hm hC a
  obtain ⟨b,hb⟩ := Finite.exists_min f
  refine ⟨f b,f0 b,?_⟩
  intro ε e0 hε G N _ _ _ _ _ _ _ _ _ _ _ R ν _ _ β P h hβ J tame a c hc n fit
  have := h.prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have c0 : 0 < 4*(β / Fintype.card N / 2) := by positivity
  have : IsProbabilityMeasure (WilsonGaussLaw.kick N (4*(β / Fintype.card N / 2))) := WilsonGaussLaw.kick_prob c0
  -- The noise has the size λ = N²/β.
  have size : 2 * Fintype.card N / (4*(β / Fintype.card N / 2)) = (Fintype.card N : ℝ)^2/β := by
    field_simp
    norm_num
  refine hf a (γ := WilsonGaussLaw.kick N (4*(β / Fintype.card N / 2))) e0 (hε.trans (hb a)) (by positivity)
    (WilsonGaussLaw.kick_inv _) (fun n => ?_) (fun hE _ _ => axis_step h hβ hE) tame hc fit
  have k := WilsonGaussMoment.kick_fine (N := N) c0 n
  rwa [size] at k

end
end Theory.WilsonSlipLevel
