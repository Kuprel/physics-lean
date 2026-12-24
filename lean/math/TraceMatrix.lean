import math.TraceState

/-!
# Sizes of random matrices with constants which do not depend on the size of the matrices

Let μ be a probability measure on a compact space, and let F be a continuous function with values in the
complex N×N matrices. `size μ n F` is the norm (∫ tr (F*F)^(p/2) dμ)^(1/p) with p = 2^(n+1), where tr is the
normalised trace. It is defined by recursion. `Fine μ n F A` says that F is continuous and that this norm is
at most A. The product of two functions of level n+1 has level n, and its size is at most the product of the
sizes (`Fine.mul`). A unitary function has the size 1, whatever N is.

`level n M` is the norm of a single matrix, and `size_pow` expresses the norms of functions by these numbers.
`Fine.step` is the bound for one step with a symmetric variable, and `Fine.walk` is the bound for many
steps. The even parts add up, and the odd parts add up in quadrature.
-/

set_option autoImplicit false

namespace Theory.TraceMatrix
open Finset MeasureTheory Theory.TraceNorm Theory.TraceState
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexConjugate ComplexOrder
noncomputable section

variable {Ω : Type*} {N : Type} [Fintype N]

/-- The norm of level n of a matrix function. The exponent is 2^(n+1). -/
def size [MeasurableSpace Ω] (μ : Measure Ω) : ℕ → (Ω → Matrix N N ℂ) → ℝ
  | 0, F => √(∫ x, ((F x)ᴴ * F x).trace.re / Fintype.card N ∂μ)
  | n+1, F => √(size μ n fun x => (F x)ᴴ * F x)

/-- F is continuous, and its norm of level n is at most A. -/
structure Fine [TopologicalSpace Ω] [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) (F : Ω → Matrix N N ℂ)
    (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  cont : Continuous F
  le : size μ n F ≤ A

/-- The norm of level n of a single matrix. -/
def level : ℕ → Matrix N N ℂ → ℝ
  | 0, M => √((Mᴴ * M).trace.re / Fintype.card N)
  | n+1, M => √(level n (Mᴴ * M))

/-- The operator norm. -/
def top [DecidableEq N] (M : Matrix N N ℂ) : ℝ := ‖M‖

theorem trace_pos (M : Matrix N N ℂ) : 0 ≤ (Mᴴ * M).trace.re := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg
  exact (Complex.le_def.mp h).1

section
variable [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

theorem cont_int {E : Type*} [NormedAddCommGroup E] [SecondCountableTopologyEither Ω E] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → E} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [DecidableEq N]

omit [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [DecidableEq N] in
theorem trace_cont (F : C(Ω,Matrix N N ℂ)) : Continuous fun x => (F x).trace / (Fintype.card N : ℂ) :=
  F.continuous.matrix_trace.div_const _

variable (N) in
theorem trace_bound : ∃ K : ℝ, ∀ M : Matrix N N ℂ, ‖M.trace / (Fintype.card N : ℂ)‖ ≤ K * ‖M‖ := by
  let L : Matrix N N ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap N ℂ ℂ)
  refine ⟨‖L‖ / Fintype.card N,fun M => ?_⟩
  rw [norm_div,Complex.norm_natCast,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (L.le_opNorm M) (Nat.cast_nonneg _)

variable [Nonempty N]

variable (N) in
/-- The expectation of the normalised trace. -/
def mean (μ : Measure Ω) [IsProbabilityMeasure μ] : State C(Ω,Matrix N N ℂ) where
  map := LinearMap.mkContinuousOfExistsBound
    { toFun := fun F => ∫ x, (F x).trace / (Fintype.card N : ℂ) ∂μ
      map_add' := fun F H => by
        rw [← integral_add (cont_int μ (trace_cont F)) (cont_int μ (trace_cont H))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [ContinuousMap.add_apply,Matrix.trace_add,add_div]
      map_smul' := fun r F => by
        rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [ContinuousMap.smul_apply,Matrix.trace_smul,smul_eq_mul,mul_div_assoc] } (by
      obtain ⟨K,hK⟩ := trace_bound N
      have K0 : 0 ≤ |K| := abs_nonneg K
      refine ⟨|K|,fun F => ?_⟩
      have b : ∀ x, ‖(F x).trace / (Fintype.card N : ℂ)‖ ≤ |K| * ‖F‖ := fun x =>
        (hK (F x)).trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (F.norm_coe_le_norm x) K0))
      have c := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall b)
      rwa [probReal_univ,mul_one] at c)
  comm F H := by
    change ∫ x, ((F * H) x).trace / (Fintype.card N : ℂ) ∂μ = ∫ x, ((H * F) x).trace / (Fintype.card N : ℂ) ∂μ
    simp only [ContinuousMap.mul_apply,Matrix.trace_mul_comm (F _)]
  map_star F := by
    change ∫ x, ((star F) x).trace / (Fintype.card N : ℂ) ∂μ = conj (∫ x, (F x).trace / (Fintype.card N : ℂ) ∂μ)
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ContinuousMap.star_apply,Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose,map_div₀,
      Complex.conj_natCast,Complex.star_def]
  pos F := by
    change 0 ≤ (∫ x, ((star F * F) x).trace / (Fintype.card N : ℂ) ∂μ).re
    have e := Complex.reCLM.integral_comp_comm (cont_int μ (trace_cont (star F * F)))
    change ∫ x, (((star F * F) x).trace / (Fintype.card N : ℂ)).re ∂μ = _ at e
    refine le_of_le_of_eq (integral_nonneg fun x => ?_) e
    dsimp only
    rw [Complex.div_natCast_re]
    exact div_nonneg (trace_pos (F x)) (Nat.cast_nonneg _)
  one := by
    change ∫ x, ((1 : C(Ω,Matrix N N ℂ)) x).trace / (Fintype.card N : ℂ) ∂μ = 1
    have c : (Fintype.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [ContinuousMap.one_apply,Matrix.trace_one,div_self c,integral_const,probReal_univ,one_smul]

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mean_map (F : C(Ω,Matrix N N ℂ)) :
    (mean N μ).map F = ∫ x, (F x).trace / (Fintype.card N : ℂ) ∂μ := rfl

theorem mean_trace (F : C(Ω,Matrix N N ℂ)) :
    (mean N μ).trace.map F = ∫ x, (F x).trace.re / Fintype.card N ∂μ := by
  rw [State.trace_map,mean_map]
  have e := Complex.reCLM.integral_comp_comm (cont_int μ (trace_cont F))
  refine e.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  exact Complex.div_natCast_re _ _

/-- The size is the norm of the trace `mean N μ`. -/
theorem size_eq (n : ℕ) (F : C(Ω,Matrix N N ℂ)) : size μ n F = (mean N μ).trace.norm n F := by
  induction n generalizing F with
  | zero =>
    simp only [size,Trace.norm]
    rw [mean_trace]
    rfl
  | succ n ih =>
    simp only [size,Trace.norm]
    exact congrArg Real.sqrt (ih (star F * F))

end

theorem size_comp [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω}
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} {T : Ω' → Ω} (hT : MeasurePreserving T μ' μ)
    {F : Ω → Matrix N N ℂ} (c : Continuous F) (n : ℕ) : size μ' n (fun x => F (T x)) = size μ n F := by
  induction n generalizing F with
  | zero =>
    simp only [size]
    congr 1
    have c' : Continuous fun x => ((F x)ᴴ * F x).trace.re / (Fintype.card N : ℝ) :=
      (Complex.continuous_re.comp (c.matrix_conjTranspose.mul c).matrix_trace).div_const _
    have e := integral_map (μ := μ') hT.measurable.aemeasurable (c'.aestronglyMeasurable (μ := μ'.map T))
    rw [hT.map_eq] at e
    exact e.symm
  | succ n ih =>
    simp only [size]
    exact congrArg Real.sqrt (ih (c.matrix_conjTranspose.mul c))

/-! ## The calculus of sizes -/

namespace Fine
variable [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ} {F H : Ω → Matrix N N ℂ} {A B : ℝ}

theorem mono (h : Fine μ n F A) (k : A ≤ B) : Fine μ n F B := ⟨h.nonneg.trans k,h.cont,h.le.trans k⟩

theorem of_eq (h : Fine μ n F A) (k : ∀ x, H x = F x) : Fine μ n H A := (funext k : H = F) ▸ h

variable [CompactSpace Ω] [OpensMeasurableSpace Ω] [DecidableEq N] [Nonempty N] [IsProbabilityMeasure μ]

theorem iff_norm (c : Continuous F) : Fine μ n F A ↔ (mean N μ).trace.norm n ⟨F,c⟩ ≤ A := by
  rw [← size_eq]
  exact ⟨fun h => h.le,fun h => ⟨(by
    have k := (mean N μ).trace.norm_nonneg n ⟨F,c⟩
    rw [← size_eq] at k
    exact k.trans h),c,h⟩⟩

theorem to_norm (h : Fine μ n F A) : (mean N μ).trace.norm n ⟨F,h.cont⟩ ≤ A := (iff_norm h.cont).mp h

theorem zero : Fine μ n (fun _ => (0 : Matrix N N ℂ)) 0 :=
  (iff_norm continuous_const).mpr ((mean N μ).trace.norm_zero n).le

theorem one : Fine μ n (fun _ => (1 : Matrix N N ℂ)) 1 :=
  (iff_norm continuous_const).mpr ((mean N μ).trace.norm_one n).le

theorem add (h : Fine μ n F A) (k : Fine μ n H B) : Fine μ n (fun x => F x + H x) (A+B) :=
  (iff_norm (h.cont.add k.cont)).mpr (((mean N μ).trace.norm_add n ⟨F,h.cont⟩ ⟨H,k.cont⟩).trans
    (add_le_add h.to_norm k.to_norm))

theorem neg (h : Fine μ n F A) : Fine μ n (fun x => -F x) A :=
  (iff_norm h.cont.neg).mpr (((mean N μ).trace.norm_neg n ⟨F,h.cont⟩).trans_le h.to_norm)

theorem sub (h : Fine μ n F A) (k : Fine μ n H B) : Fine μ n (fun x => F x - H x) (A+B) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem swap (h : Fine μ n (fun x => F x - H x) A) : Fine μ n (fun x => H x - F x) A :=
  h.neg.of_eq fun _ => (neg_sub _ _).symm

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Ω → Matrix N N ℂ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Fine μ n (f i) (a i)) : Fine μ n (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem lower (h : Fine μ n F A) (k : m ≤ n) : Fine μ m F A :=
  (iff_norm h.cont).mpr (((mean N μ).trace.norm_mono k _).trans h.to_norm)

theorem smul (h : Fine μ n F A) (c : ℝ) : Fine μ n (fun x => c • F x) (|c| * A) :=
  (iff_norm (h.cont.const_smul c)).mpr (((mean N μ).trace.norm_smul n c ⟨F,h.cont⟩).trans_le
    (mul_le_mul_of_nonneg_left h.to_norm (abs_nonneg c)))

theorem expect {ι : Type*} {s : Finset ι} {f : ι → Ω → Matrix N N ℂ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Fine μ n (f i) (a i)) : Fine μ n (fun x => 𝔼 i ∈ s, f i x) (𝔼 i ∈ s, a i) := by
  have k := (sum h).smul (s.card : ℝ)⁻¹
  rw [abs_of_nonneg (by positivity)] at k
  refine (k.mono (le_of_eq ?_)).of_eq fun x => ?_
  · rw [expect_eq_sum_div_card,div_eq_inv_mul]
  · rw [Finset.expect,← NNRat.cast_smul_eq_nnqsmul ℝ]
    simp

theorem expect_const {ι : Type*} {s : Finset ι} {f : ι → Ω → Matrix N N ℂ} (hA : 0 ≤ A)
    (h : ∀ i ∈ s, Fine μ n (f i) A) : Fine μ n (fun x => 𝔼 i ∈ s, f i x) A := by
  refine (expect h).mono ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hA
  · rw [Finset.expect_const hs]

/-- **Hoelder's inequality.** -/
theorem mul (h : Fine μ (n+1) F A) (k : Fine μ (n+1) H B) : Fine μ n (fun x => F x * H x) (A*B) :=
  (iff_norm (h.cont.mul k.cont)).mpr (((mean N μ).trace.norm_mul n ⟨F,h.cont⟩ ⟨H,k.cont⟩).trans
    (mul_le_mul h.to_norm k.to_norm ((mean N μ).trace.norm_nonneg _ _) h.nonneg))

theorem star (h : Fine μ n F A) : Fine μ n (fun x => (F x)ᴴ) A :=
  (iff_norm h.cont.matrix_conjTranspose).mpr (((mean N μ).trace.norm_star n ⟨F,h.cont⟩).trans_le h.to_norm)

/-- Multiplication by an isometry from the left. -/
theorem left (h : Fine μ n F A) {U : Ω → Matrix N N ℂ} (cU : Continuous U) (hU : ∀ x, (U x)ᴴ * U x = 1) :
    Fine μ n (fun x => U x * F x) A :=
  (iff_norm (cU.mul h.cont)).mpr (((mean N μ).trace.norm_left (u := ⟨U,cU⟩)
    (ContinuousMap.ext hU) n ⟨F,h.cont⟩).trans_le h.to_norm)

/-- Multiplication by a coisometry from the right. -/
theorem right (h : Fine μ n F A) {U : Ω → Matrix N N ℂ} (cU : Continuous U) (hU : ∀ x, U x * (U x)ᴴ = 1) :
    Fine μ n (fun x => F x * U x) A :=
  (iff_norm (h.cont.mul cU)).mpr (((mean N μ).trace.norm_right (u := ⟨U,cU⟩)
    (ContinuousMap.ext hU) n ⟨F,h.cont⟩).trans_le h.to_norm)

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Nonempty N] in
theorem norm_le_of_top {c : Ω → Matrix N N ℂ} (cc : Continuous c) {K : ℝ} (K0 : 0 ≤ K)
    (hc : ∀ x, top (c x) ≤ K) : ‖(⟨c,cc⟩ : C(Ω,Matrix N N ℂ))‖ ≤ K :=
  (ContinuousMap.norm_le _ K0).mpr hc

/-- Multiplication by a function with bounded operator norm. -/
theorem top_left (h : Fine μ n F A) {c : Ω → Matrix N N ℂ} (cc : Continuous c) {K : ℝ} (K0 : 0 ≤ K)
    (hc : ∀ x, top (c x) ≤ K) : Fine μ n (fun x => c x * F x) (K*A) :=
  (iff_norm (cc.mul h.cont)).mpr (((mean N μ).norm_mul_le n ⟨c,cc⟩ ⟨F,h.cont⟩).trans
    (mul_le_mul (norm_le_of_top cc K0 hc) h.to_norm ((mean N μ).trace.norm_nonneg _ _) K0))

theorem top_right (h : Fine μ n F A) {c : Ω → Matrix N N ℂ} (cc : Continuous c) {K : ℝ} (K0 : 0 ≤ K)
    (hc : ∀ x, top (c x) ≤ K) : Fine μ n (fun x => F x * c x) (A*K) :=
  (iff_norm (h.cont.mul cc)).mpr (((mean N μ).norm_mul_le_right n ⟨F,h.cont⟩ ⟨c,cc⟩).trans
    (mul_le_mul h.to_norm (norm_le_of_top cc K0 hc) (norm_nonneg _) h.nonneg))

theorem bounded (cF : Continuous F) (A0 : 0 ≤ A) (h : ∀ x, top (F x) ≤ A) : Fine μ n F A :=
  (iff_norm cF).mpr (((mean N μ).norm_le_norm n ⟨F,cF⟩).trans (norm_le_of_top cF A0 h))

omit [CompactSpace Ω] [DecidableEq N] [Nonempty N] [IsProbabilityMeasure μ] in
/-- A change of variables. -/
theorem comp {Ω' : Type*} [TopologicalSpace Ω'] [MeasurableSpace Ω'] {μ' : Measure Ω'} {T : Ω' → Ω}
    (h : Fine μ n F A) (cT : Continuous T) (hT : MeasurePreserving T μ' μ) :
    Fine μ' n (fun x => F (T x)) A :=
  ⟨h.nonneg,h.cont.comp cT,(size_comp hT h.cont n).trans_le h.le⟩

/-! ## Symmetric steps -/

/-- **A step with a symmetric variable.** -/
theorem step {T : Ω → Ω} (cT : Continuous T) (hT : MeasurePreserving T μ μ) {X h : Ω → Matrix N N ℂ}
    (ch : Continuous h) (fix : ∀ x, X (T x) = X x) {a b c : ℝ} (hX : Fine μ n X a)
    (hv : Fine μ n (fun x => (1/2 : ℝ) • (h x + h (T x))) b)
    (hu : Fine μ n (fun x => (1/2 : ℝ) • (h x - h (T x))) c) :
    Fine μ n (fun x => X x + h x) (√((a+b)^2 + (2^(n+1) - 1) * c^2)) := by
  have hY : Fine μ n (fun x => X x + (1/2 : ℝ) • (h x + h (T x))) (a+b) := hX.add hv
  let Y : C(Ω,Matrix N N ℂ) := ⟨_,hY.cont⟩
  let u : C(Ω,Matrix N N ℂ) := ⟨_,hu.cont⟩
  have c1 : Continuous fun x => X x + h x := hX.cont.add ch
  have e1 : (⟨_,c1⟩ : C(Ω,Matrix N N ℂ)) = Y + u := ContinuousMap.ext fun x => by
    change X x + h x = (X x + (1/2 : ℝ) • (h x + h (T x))) + (1/2 : ℝ) • (h x - h (T x))
    module
  have c2 : Continuous fun x => X (T x) + h (T x) := c1.comp cT
  have e2 : (⟨_,c2⟩ : C(Ω,Matrix N N ℂ)) = Y - u := ContinuousMap.ext fun x => by
    change X (T x) + h (T x) = (X x + (1/2 : ℝ) • (h x + h (T x))) - (1/2 : ℝ) • (h x - h (T x))
    rw [fix]
    module
  let t := (mean N μ).trace
  have same : t.norm n (Y + u) = t.norm n (Y - u) := by
    rw [← e1,← e2,← size_eq,← size_eq]
    exact (size_comp hT c1 n).symm
  have two := t.two_point n Y u
  have p1 : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
  refine (iff_norm c1).mpr ?_
  rw [e1]
  refine Real.le_sqrt_of_sq_le ?_
  have y2 := pow_le_pow_left₀ (t.norm_nonneg n Y) hY.to_norm 2
  have u2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (t.norm_nonneg n u) hu.to_norm 2)
    (sub_nonneg.mpr p1)
  rw [← same] at two
  linarith only [two,y2,u2]

/-- **Many steps with symmetric variables.** The even parts add up, and the odd parts add up in
quadrature. -/
theorem walk {ι : Type*} [DecidableEq ι] {T : ι → Ω → Ω} (cT : ∀ l, Continuous (T l))
    (hT : ∀ l, MeasurePreserving (T l) μ μ) {X : Finset ι → Ω → Matrix N N ℂ} (cX : ∀ S, Continuous (X S))
    (start : ∀ x, X ∅ x = 0) (fix : ∀ S l, l ∉ S → ∀ x, X S (T l x) = X S x) {b c : ι → ℝ}
    (hv : ∀ S l, l ∉ S → Fine μ n (fun x => (1/2 : ℝ) •
      ((X (insert l S) x - X S x) + (X (insert l S) (T l x) - X S x))) (b l))
    (hu : ∀ S l, l ∉ S → Fine μ n (fun x => (1/2 : ℝ) •
      (X (insert l S) x - X (insert l S) (T l x))) (c l)) (S : Finset ι) :
    Fine μ n (X S) (∑ l ∈ S, b l + √((2^(n+1) - 1) * ∑ l ∈ S, c l^2)) := by
  have k0 : (0:ℝ) ≤ 2^(n+1) - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  generalize hk : (2:ℝ)^(n+1) - 1 = k at k0
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,mul_zero,Real.sqrt_zero,add_zero]
    exact zero.of_eq start
  | insert l S hl ih =>
    have s := step (cT l) (hT l) (X := X S) (h := fun x => X (insert l S) x - X S x)
      ((cX _).sub (cX _)) (fix S l hl) ih ((hv S l hl).of_eq fun x => by rw [fix S l hl])
      ((hu S l hl).of_eq fun x => by
        rw [fix S l hl]
        congr 1
        abel)
    rw [hk] at s
    refine (s.mono ?_).of_eq fun x => (add_sub_cancel _ _).symm
    have B0 : 0 ≤ b l := (hv S l hl).nonneg
    have V0 : 0 ≤ k * ∑ l ∈ S, c l^2 := mul_nonneg k0 (sum_nonneg fun _ _ => sq_nonneg _)
    have U0 := Real.sqrt_nonneg (k * ∑ l ∈ S, c l^2)
    have U2 := Real.sq_sqrt V0
    rw [sum_insert hl,sum_insert hl]
    set U := √(k * ∑ l ∈ S, c l^2) with hU
    have W0 : 0 ≤ k * (c l^2 + ∑ l ∈ S, c l^2) := by
      rw [mul_add]
      exact add_nonneg (mul_nonneg k0 (sq_nonneg _)) V0
    have Z0 := Real.sqrt_nonneg (k * (c l^2 + ∑ l ∈ S, c l^2))
    have Z2 := Real.sq_sqrt W0
    have UZ : U ≤ √(k * (c l^2 + ∑ l ∈ S, c l^2)) := Real.sqrt_le_sqrt (by
      rw [mul_add]
      exact le_add_of_nonneg_left (mul_nonneg k0 (sq_nonneg _)))
    set Z := √(k * (c l^2 + ∑ l ∈ S, c l^2)) with hZ
    have P0 : 0 ≤ ∑ l ∈ S, b l + b l :=
      add_nonneg (sum_nonneg fun j _ => (hv ∅ j (notMem_empty j)).nonneg) B0
    refine Real.sqrt_le_iff.mpr ⟨by linarith only [P0,Z0],?_⟩
    nlinarith only [U2,Z2,UZ,P0,U0,Z0,mul_le_mul_of_nonneg_left UZ P0]

end Fine

/-! ## Single matrices -/

section
variable [DecidableEq N] [Nonempty N]

omit [DecidableEq N] [Nonempty N] in
theorem level_eq (n : ℕ) (M : Matrix N N ℂ) : level n M = size (Measure.dirac ()) n fun _ : Unit => M := by
  induction n generalizing M with
  | zero => simp [level,size]
  | succ n ih => simp only [level,size,ih]

/-- A bound for a single matrix is a bound for a constant function. -/
theorem fine_level {n : ℕ} {M : Matrix N N ℂ} {A : ℝ} :
    Fine (Measure.dirac ()) n (fun _ : Unit => M) A ↔ level n M ≤ A := by
  rw [Fine.iff_norm continuous_const,← size_eq,level_eq]
  rfl

theorem level_nonneg (n : ℕ) (M : Matrix N N ℂ) : 0 ≤ level n M := (fine_level.mpr le_rfl).nonneg

variable [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem size_trace (n : ℕ) {F : Ω → Matrix N N ℂ} (c : Continuous F) :
    size μ n F ^ 2^(n+1) = ∫ x, (((F x)ᴴ * F x)^2^n).trace.re / Fintype.card N ∂μ := by
  have e := (mean N μ).trace.norm_pow n ⟨F,c⟩
  rw [← size_eq,mean_trace] at e
  exact e

theorem level_trace (n : ℕ) (M : Matrix N N ℂ) :
    level n M ^ 2^(n+1) = ((Mᴴ * M)^2^n).trace.re / Fintype.card N := by
  rw [level_eq,size_trace n continuous_const]
  simp

/-- The size of a function is the L^p norm of the norms of its values. -/
theorem size_pow (n : ℕ) {F : Ω → Matrix N N ℂ} (c : Continuous F) :
    size μ n F ^ 2^(n+1) = ∫ x, level n (F x) ^ 2^(n+1) ∂μ := by
  simp only [size_trace n c,level_trace]

omit [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [DecidableEq N] [Nonempty N] in
theorem level_cont (n : ℕ) {F : Ω → Matrix N N ℂ} (c : Continuous F) : Continuous fun x => level n (F x) := by
  induction n generalizing F with
  | zero =>
    simp only [level]
    exact ((Complex.continuous_re.comp (c.matrix_conjTranspose.mul c).matrix_trace).div_const _).sqrt
  | succ n ih =>
    simp only [level]
    exact (ih (c.matrix_conjTranspose.mul c)).sqrt

/-- Comparison of the values. -/
theorem Fine.of_level {n : ℕ} {F H : Ω → Matrix N N ℂ} {A : ℝ} (h : Fine μ n H A) (cF : Continuous F)
    (k : ∀ x, level n (F x) ≤ level n (H x)) : Fine μ n F A := by
  have s0 : 0 ≤ size μ n H := by
    rw [show size μ n H = _ from size_eq n ⟨H,h.cont⟩]
    exact (mean N μ).trace.norm_nonneg _ _
  refine ⟨h.nonneg,cF,(Trace.norm_le_of_pow (n := n) s0 ?_).trans h.le⟩
  rw [size_pow n cF,size_pow n h.cont]
  refine integral_mono (cont_int μ ((level_cont n cF).pow _)) (cont_int μ ((level_cont n h.cont).pow _))
    fun x => ?_
  exact pow_le_pow_left₀ (level_nonneg n _) (k x) _

end

/-! ## The operator norm -/

section
variable [DecidableEq N]

theorem top_nonneg (M : Matrix N N ℂ) : 0 ≤ top M := norm_nonneg M

theorem top_mul (A B : Matrix N N ℂ) : top (A * B) ≤ top A * top B := norm_mul_le A B

theorem top_add (A B : Matrix N N ℂ) : top (A + B) ≤ top A + top B := norm_add_le A B

theorem top_sub (A B : Matrix N N ℂ) : top (A - B) ≤ top A + top B := norm_sub_le A B

theorem top_star (A : Matrix N N ℂ) : top Aᴴ = top A := norm_star A

theorem top_smul (c : ℝ) (A : Matrix N N ℂ) : top (c • A) = |c| * top A := by
  unfold top
  rw [norm_smul,Real.norm_eq_abs]

theorem top_uni {U : Matrix N N ℂ} (h : Uᴴ * U = 1) : top U ≤ 1 := by
  have e : ‖U‖ * ‖U‖ = ‖(1 : Matrix N N ℂ)‖ := by
    rw [← h]
    exact (CStarRing.norm_star_mul_self (x := U)).symm
  have o : ‖(1 : Matrix N N ℂ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty N with i | i
    · rw [Subsingleton.elim (1 : Matrix N N ℂ) 0,norm_zero]
      exact zero_le_one
    · exact CStarRing.norm_one.le
  have p := norm_nonneg U
  change ‖U‖ ≤ 1
  nlinarith only [e,o,p]

end
end
end Theory.TraceMatrix
