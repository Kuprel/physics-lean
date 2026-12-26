import math.PositiveStep
import math.HeatGenerator

/-!
# The Hamiltonian of a positive time step

`Generates A T` says that T = e^(-A). Precisely, A is the generator of a strongly continuous
semigroup of symmetric operators F(s), s ≥ 0, with F(1) = T, in the sense of
`math.HeatGenerator`. So F(s) = e^(-sA).

Let T be a positive operator of norm at most 1 on a complex Hilbert space.

* There is an operator A with T = e^(-A) if and only if T is injective (`generates_iff`), and
  then there is only one (`Generates.unique`).
* A is self-adjoint and nonnegative, in general unbounded (`Generates.self_adjoint`,
  `Generates.nonneg`). Its semigroup consists of the powers T^s.
* A vector fixed by T is a null vector of A. On the vectors orthogonal to it, T ≤ e^(-m) holds
  if and only if A ≥ m (`Generates.mass_iff`), and then A has no spectrum in the interval
  (0,m) (`Generates.clear`).

`GeneratesOn A T` is the same statement for a step T which lives on a closed subspace K. It
applies when T kills everything orthogonal to K and nothing in K.

Injectivity cannot be dropped. If T ψ = 0 for some ψ ≠ 0, then the powers T^s all send ψ to
zero, and they do not converge to ψ as s → 0.
-/

set_option autoImplicit false

namespace Theory.PositiveHeat
open Filter Topology HeatGenerator
open scoped InnerProductSpace
noncomputable section

/-! ## The heat equation of a symmetric semigroup -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (F : Flow E)

/-- The heat equation in integral form. -/
theorem orbit (x : (H F).domain) {t : ℝ} (ht : 0 ≤ t) :
    F.T t x.val = x.val - primitive F (H F x) t := by
  apply ext_inner_right ℂ
  intro z
  have h := symmetric F x (test F z ht)
  rw [H_test,inner_neg_right,inner_sub_right] at h
  change ⟪_,primitive F z t⟫_ℂ = _ at h
  rw [move] at h
  rw [F.symm,inner_sub_left,h]
  abel

/-- The heat equation at every time. -/
theorem equation (x : (H F).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => F.T s x.val) (-F.T t (H F x)) halfLine t :=
  ((fundamental F (H F x) t).const_sub x.val).hasDerivWithinAt.congr
    (fun _ hs => orbit F x hs) (orbit F x ht)

omit [CompleteSpace E] in
/-- The semigroup keeps the domain of its generator and commutes with it. -/
theorem stays (x : (H F).domain) {t : ℝ} (ht : 0 ≤ t) :
    (F.T t x.val,F.T t (H F x)) ∈ (H F).graph := by
  have c {s : ℝ} (hs : 0 ≤ s) : F.T s (F.T t x.val) = F.T t (F.T s x.val) := by
    rw [← F.add _ _ hs ht,← F.add _ _ ht hs,add_comm]
  have h : HasDerivWithinAt (fun s => F.T s (F.T t x.val)) (-F.T t (H F x)) halfLine 0 := by
    have a := ((F.T t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 (derivative F x)
    rw [map_neg] at a
    exact a.congr (fun s hs => c hs) (c le_rfl)
  refine (H F).mem_graph_iff.mpr ⟨⟨_,h.differentiableWithinAt⟩,rfl,?_⟩
  exact (congrArg Neg.neg (h.derivWithin unique)).trans (neg_neg _)

variable {F}

/-- Two semigroups with the same generator agree. -/
theorem same_flow {G : Flow E} (h : H F = H G) {t : ℝ} (ht : 0 ≤ t) : F.T t = G.T t := by
  have sym : (H F).IsFormalAdjoint (H G) := by
    rw [h]
    exact symmetric G
  have key (x : (H F).domain) (y : (H G).domain) :
      ⟪F.T t x.val,y.val⟫_ℂ = ⟪x.val,G.T t y.val⟫_ℂ := by
    have c : Continuous fun s : ℝ => ⟪F.T s x.val,G.T (t-s) y.val⟫_ℂ :=
      (F.strong _).inner ((G.strong _).comp (continuous_const.sub continuous_id))
    have d : ∀ s ∈ Set.Ico 0 t,
        HasDerivWithinAt (fun s : ℝ => ⟪F.T s x.val,G.T (t-s) y.val⟫_ℂ) 0 (Set.Ici s) s := by
      intro s hs
      have p := sub_pos.mpr hs.2
      have a := (equation F x hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)
      have b := ((equation G y p.le).hasDerivAt (Ici_mem_nhds p)).comp_const_sub t s
      rw [neg_neg] at b
      refine (a.inner ℂ b.hasDerivWithinAt).congr_deriv ?_
      obtain ⟨u,hu,eu⟩ := (H F).mem_graph_iff.mp (stays F x hs.1)
      obtain ⟨v,hv,ev⟩ := (H G).mem_graph_iff.mp (stays G y p.le)
      have q := sym u v
      change u.val = F.T s x.val at hu
      change v.val = G.T (t-s) y.val at hv
      change H F u = F.T s (H F x) at eu
      change H G v = G.T (t-s) (H G y) at ev
      rw [eu,ev,hu,hv] at q
      rw [inner_neg_left,q,add_neg_cancel]
    have e := constant_of_has_deriv_right_zero c.continuousOn d t ⟨ht,le_rfl⟩
    simpa only [sub_self,sub_zero,F.zero,G.zero] using e
  refine ContinuousLinearMap.ext fun y => (HeatGenerator.dense G).induction
    (P := fun y => F.T t y = G.T t y) (fun y hy => ?_)
    (isClosed_eq (F.T t).continuous (G.T t).continuous) y
  refine (HeatGenerator.dense F).eq_of_inner_right ℂ fun x hx => ?_
  rw [← F.symm]
  exact key ⟨x,hx⟩ ⟨y,hy⟩

omit [CompleteSpace E] in
/-- The generator depends only on the times s ≥ 0. -/
theorem same_generator {G : Flow E} (h : ∀ s, 0 ≤ s → F.T s = G.T s) : H F = H G := by
  have k (x : E) : Set.EqOn (fun s => F.T s x) (fun s => G.T s x) halfLine := fun s hs => by
    simp only [h s hs]
  refine LinearPMap.ext (Submodule.ext fun x => ?_) fun x _ _ => ?_
  · change DifferentiableWithinAt ℝ (fun t => F.T t x) halfLine 0 ↔
      DifferentiableWithinAt ℝ (fun t => G.T t x) halfLine 0
    exact ⟨fun d => d.congr (fun s hs => (k x hs).symm) (k x (Set.mem_Ici.mpr le_rfl)).symm,
      fun d => d.congr (k x) (k x (Set.mem_Ici.mpr le_rfl))⟩
  change -derivWithin (fun t => F.T t x) halfLine 0 = -derivWithin (fun t => G.T t x) halfLine 0
  rw [derivWithin_congr (k x) (k x (Set.mem_Ici.mpr le_rfl))]

omit [CompleteSpace E] in
theorem twice (F : Flow E) {s : ℝ} (hs : 0 ≤ s) : F.T s * F.T s = F.T (s+s) :=
  ContinuousLinearMap.ext fun x => (F.add s s hs hs x).symm

/-- The operators of a symmetric semigroup are positive. -/
theorem positive (F : Flow E) {s : ℝ} (hs : 0 ≤ s) : (F.T s).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.mpr
    ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (F.symm s),fun x => ?_⟩
  change 0 ≤ (⟪F.T s x,x⟫_ℂ).re
  have e := twice F (div_nonneg hs zero_le_two)
  rw [add_halves] at e
  rw [← e,mul_apply_eq_comp,F.symm]
  exact inner_self_nonneg (𝕜 := ℂ)

/-- A symmetric semigroup is determined by its value at time 1. -/
theorem determined {G : Flow E} (h : F.T 1 = G.T 1) {t : ℝ} (ht : 0 ≤ t) : F.T t = G.T t := by
  have small (k : ℕ) : F.T ((1/2)^k) = G.T ((1/2)^k) := by
    induction k with
    | zero => simpa only [pow_zero] using h
    | succ k ih =>
      have sq (F : Flow E) : F.T ((1/2)^(k+1)) * F.T ((1/2)^(k+1)) = F.T ((1/2)^k) := by
        rw [twice F (by positivity)]
        congr 1
        ring
      have pos (F : Flow E) : 0 ≤ F.T ((1/2)^(k+1)) :=
        ContinuousLinearMap.nonneg_iff_isPositive.mpr (positive F (by positivity))
      rw [← CFC.sqrt_unique (sq F) (pos F),← CFC.sqrt_unique (sq G) (pos G),ih]
  have mult (F : Flow E) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : F.T (n*s) = F.T s ^ n := by
    induction n with
    | zero =>
      refine ContinuousLinearMap.ext fun x => ?_
      rw [Nat.cast_zero,zero_mul,F.zero,pow_zero]
      rfl
    | succ n ih =>
      refine ContinuousLinearMap.ext fun x => ?_
      rw [Nat.cast_succ,add_mul,one_mul,F.add _ _ (by positivity) hs,ih,pow_succ]
      rfl
  -- approximate t by multiples of 2^(-k)
  let a (k : ℕ) : ℝ := (⌊t * 2^k⌋₊ : ℝ) * (1/2)^k
  have la : Tendsto a atTop (𝓝 t) := by
    refine ((tendsto_nat_floor_mul_div_atTop ht).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).congr fun k => ?_
    change (⌊t * 2^k⌋₊ : ℝ) / 2^k = (⌊t * 2^k⌋₊ : ℝ) * (1/2)^k
    rw [div_eq_mul_inv,one_div,inv_pow]
  refine ContinuousLinearMap.ext fun x => tendsto_nhds_unique
    (((F.strong x).tendsto t).comp la) ((((G.strong x).tendsto t).comp la).congr fun k => ?_)
  change G.T (a k) x = F.T (a k) x
  rw [mult F _ (by positivity),mult G _ (by positivity),small]

/-! ## A lower bound for the generator -/

/-- If the generator is at least m on its domain, orthogonally to a fixed vector Ω, then the
semigroup decays at least like e^(-mt) there. -/
theorem decay {Ω : E} (n : ‖Ω‖ = 1) (v : ∀ t, F.T t Ω = Ω) {m : ℝ}
    (g : ∀ x y : E, (x,y) ∈ (H F).graph → ⟪Ω,x⟫_ℂ = 0 → m * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (o : ⟪Ω,x⟫_ℂ = 0) : ‖F.T t x‖ ≤ Real.exp (-m*t) * ‖x‖ := by
  have norm (y : E) : (⟪y,y⟫_ℂ).re = ‖y‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  -- on the domain this is a differential inequality
  have core (x : (H F).domain) (o : ⟪Ω,x.val⟫_ℂ = 0) :
      ‖F.T t x.val‖ ≤ Real.exp (-m*t) * ‖x.val‖ := by
    let u (s : ℝ) := F.T s x.val
    let N (s : ℝ) := Real.exp (2*m*s) * (⟪u s,u s⟫_ℂ).re
    have cu : Continuous u := F.strong x.val
    have c : Continuous N :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Complex.continuous_re.comp (cu.inner cu))
    have d {s : ℝ} (hs : 0 < s) : HasDerivAt N (Real.exp (2*m*s) * (2*m) * (⟪u s,u s⟫_ℂ).re +
        Real.exp (2*m*s) * (-(2 * (⟪u s,F.T s (H F x)⟫_ℂ).re))) s := by
      have a := (equation F x hs.le).hasDerivAt (Ici_mem_nhds hs)
      have b := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (a.inner ℂ a)
      have e := ((hasDerivAt_id' s).const_mul (2*m)).exp
      rw [mul_one] at e
      refine (e.mul b).congr_deriv ?_
      change Real.exp (2*m*s) * (2*m) * (⟪u s,u s⟫_ℂ).re + Real.exp (2*m*s) *
        (⟪u s,-F.T s (H F x)⟫_ℂ + ⟪-F.T s (H F x),u s⟫_ℂ).re = _
      have k : (⟪F.T s (H F x),u s⟫_ℂ).re = (⟪u s,F.T s (H F x)⟫_ℂ).re :=
        inner_re_symm (𝕜 := ℂ) _ _
      rw [inner_neg_right,inner_neg_left,Complex.add_re,Complex.neg_re,Complex.neg_re,k]
      ring
    have anti : AntitoneOn N (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) c.continuousOn (fun s hs => ?_)
        fun s hs => ?_ <;> rw [interior_Ici] at hs
      · exact (d hs).differentiableAt.differentiableWithinAt
      have hs' : (0:ℝ) < s := hs
      have q := g _ _ (stays F x hs'.le) (by rw [← F.symm,v,o])
      rw [(d hs').deriv,norm]
      have p := mul_le_mul_of_nonneg_left q (Real.exp_pos (2*m*s)).le
      linarith only [p]
    have e := anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [N,u,norm,mul_zero,Real.exp_zero,one_mul,F.zero] at e
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    have k := mul_le_mul_of_nonneg_left e (Real.exp_pos (-(2*m*t))).le
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at k
    refine k.trans_eq ?_
    rw [mul_pow,← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  -- project out Ω and use that the domain is dense
  let Q (y : E) := y - ⟪Ω,y⟫_ℂ • Ω
  have hQ : Continuous Q := by unfold Q; fun_prop
  have all : ∀ y, ‖F.T t (Q y)‖ ≤ Real.exp (-m*t) * ‖Q y‖ := fun y =>
    (HeatGenerator.dense F).induction (P := fun y => ‖F.T t (Q y)‖ ≤ Real.exp (-m*t) * ‖Q y‖)
      (fun y hy => by
        obtain ⟨w,hw,_⟩ := (H F).mem_graph_iff.mp (invariant F v)
        have k : Q y ∈ (H F).domain := (H F).domain.sub_mem hy
          ((H F).domain.smul_mem _ ((show w.val = Ω from hw) ▸ w.property))
        refine core ⟨Q y,k⟩ ?_
        change ⟪Ω,y - ⟪Ω,y⟫_ℂ • Ω⟫_ℂ = 0
        rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,n]
        simp)
      (isClosed_le (by fun_prop) (by fun_prop)) y
  have z : Q x = x := by simp only [Q,o,zero_smul,sub_zero]
  have a := all x
  rwa [z] at a

end

/-! ## The powers of a positive operator -/

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →L[ℂ] E}

theorem near_scalar {x s : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hs : 0 < s) : |x^(s+1) - x| ≤ s := by
  rcases h0.eq_or_lt with z|z
  · subst z
    rw [Real.zero_rpow (by positivity),sub_zero,abs_zero]
    exact hs.le
  have a : x^s ≤ 1 := Real.rpow_le_one h0 h1 hs.le
  have b : 1 + s * Real.log x ≤ x^s := by
    rw [Real.rpow_def_of_pos z,mul_comm (Real.log x) s,add_comm]
    exact Real.add_one_le_exp _
  have c : 1 - x⁻¹ ≤ Real.log x := Real.one_sub_inv_le_log_of_pos z
  have d : x * (1 - x⁻¹) = x - 1 := by rw [mul_sub,mul_one,mul_inv_cancel₀ z.ne']
  rw [Real.rpow_add z,Real.rpow_one,abs_sub_comm,abs_of_nonneg (by
    linarith only [mul_le_mul_of_nonneg_right a h0])]
  have e := mul_le_mul_of_nonneg_left c (mul_pos hs z).le
  have f := mul_le_mul_of_nonneg_right b h0
  have g : s * x * (1 - x⁻¹) = s * (x - 1) := by rw [mul_assoc,d]
  rw [g] at e
  have k := mul_nonneg hs.le h0
  linarith only [e,f,k]

/-- The power T^(1+s) is within s of T. -/
theorem near (p : T.IsPositive) (c : ‖T‖ ≤ 1) {s : ℝ} (hs : 0 < s) :
    ‖PositiveStep.flow T (s+1) - T‖ ≤ s := by
  have n : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr p
  have h : 0 < s+1 := by positivity
  have a : PositiveStep.flow T (s+1) = cfc (fun x : ℝ => x^(s+1)) T := by
    change T ^ (s+1).toNNReal = _
    rw [CFC.nnrpow_eq_rpow (Real.toNNReal_pos.mpr h),Real.coe_toNNReal _ h.le,
      CFC.rpow_eq_cfc_real n]
  have b : PositiveStep.flow T (s+1) - T = cfc (fun x : ℝ => x^(s+1) - x) T := by
    rw [cfc_sub (fun x : ℝ => x^(s+1)) (fun x => x) T
      (Real.continuous_rpow_const h.le).continuousOn continuousOn_id,cfc_id' ℝ T,a]
  rw [b]
  refine norm_cfc_le hs.le fun x hx => ?_
  obtain ⟨y,hy,e⟩ := PositiveStep.spectrum_unit p c ((spectrum.algebraMap_mem_iff ℂ).mpr hx)
  have k : y = x := Complex.ofReal_injective e
  rw [← k]
  exact near_scalar hy.1 hy.2 hs

/-- The powers T^s for s > 0, and 1 for s ≤ 0. -/
def power (T : E →L[ℂ] E) (s : ℝ) : E →L[ℂ] E := if 0 < s then PositiveStep.flow T s else 1

theorem power_pos {s : ℝ} (hs : 0 < s) : power T s = PositiveStep.flow T s := ite_eq_left hs

theorem power_neg {s : ℝ} (hs : s ≤ 0) : power T s = 1 := ite_eq_right hs.not_gt

theorem power_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : power T (s+t) = power T s * power T t := by
  rcases hs.eq_or_lt with z|z
  · rw [← z,zero_add,power_neg le_rfl,one_mul]
  rcases ht.eq_or_lt with w|w
  · rw [← w,add_zero,power_neg le_rfl,mul_one]
  rw [power_pos z,power_pos w,power_pos (add_pos z w),PositiveStep.flow_add z w]

theorem power_norm (p : T.IsPositive) (c : ‖T‖ ≤ 1) (s : ℝ) (x : E) : ‖power T s x‖ ≤ ‖x‖ := by
  rcases lt_or_ge 0 s with h|h
  · rw [power_pos h]
    exact ((PositiveStep.flow T s).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) (PositiveStep.flow_norm p c h))
  rw [power_neg h]
  rfl

/-- **The powers of an injective positive operator converge to 1 at time zero.** -/
theorem power_start (p : T.IsPositive) (c : ‖T‖ ≤ 1) (inj : Function.Injective T) (x : E) :
    Tendsto (fun s => power T s x) (𝓝[>] 0) (𝓝 x) := by
  -- the range of T is dense
  have range : DenseRange T := by
    have a : (LinearMap.range T.toLinearMap)ᗮ = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun y hy => inj ?_
      rw [map_zero]
      refine ext_inner_left ℂ fun z => ?_
      rw [inner_zero_right,← p.inner_left_eq_inner_right]
      exact (Submodule.mem_orthogonal _ _).mp hy _ ⟨z,rfl⟩
    have b := (Submodule.topologicalClosure_eq_top_iff).mpr a
    intro y
    have d : y ∈ (LinearMap.range T.toLinearMap).topologicalClosure := b ▸ Submodule.mem_top
    exact d
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z,hz⟩ := range.exists_dist_lt x (show 0 < ε/3 by positivity)
  have small : ∀ᶠ s : ℝ in 𝓝[>] 0, s * ‖z‖ < ε/3 := by
    have a : Tendsto (fun s : ℝ => s * ‖z‖) (𝓝[>] 0) (𝓝 (0 * ‖z‖)) :=
      (tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at a
    exact a.eventually_lt_const (by positivity)
  filter_upwards [small,self_mem_nhdsWithin] with s h1 h2
  have hs : 0 < s := h2
  have a : ‖power T s (T z) - T z‖ ≤ s * ‖z‖ := by
    have e : power T s (T z) - T z = (PositiveStep.flow T (s+1) - T) z := by
      rw [sub_apply,PositiveStep.flow_add hs one_pos,PositiveStep.flow_one p,power_pos hs]
      rfl
    rw [e]
    exact ((_ : E →L[ℂ] E).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (near p c hs) (norm_nonneg _))
  have b : ‖power T s x - power T s (T z)‖ ≤ ‖x - T z‖ := by
    rw [← map_sub]
    exact power_norm p c s _
  rw [dist_eq_norm] at hz ⊢
  have e : power T s x - x =
      (power T s x - power T s (T z)) + (power T s (T z) - T z) + (T z - x) := by abel
  rw [e]
  have f := norm_add₃_le (a := power T s x - power T s (T z)) (b := power T s (T z) - T z)
    (c := T z - x)
  rw [norm_sub_rev (T z) x] at f
  linarith only [f,a,b,hz,h1]

/-- The powers are strongly continuous. -/
theorem power_strong (p : T.IsPositive) (c : ‖T‖ ≤ 1) (inj : Function.Injective T) (x : E) :
    Continuous fun s => power T s x := by
  have on : ContinuousOn (fun s => power T s x) (Set.Ici 0) := by
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := Metric.tendsto_nhdsWithin_nhds.mp (power_start p c inj x) ε hε
    -- the distance of two orbits is at most that of the first point from the start
    have gap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (d : b - a < δ) :
        ‖power T b x - power T a x‖ < ε := by
      have q : 0 < b - a := sub_pos.mpr hab
      have e : power T b x - power T a x = power T a (power T (b-a) x - x) := by
        rw [map_sub,← mul_apply_eq_comp,← power_add ha q.le,add_sub_cancel]
      rw [e]
      refine (power_norm p c a _).trans_lt ?_
      have k := h (Set.mem_Ioi.mpr q) (by
        rw [dist_zero_right,Real.norm_of_nonneg q.le]
        exact d)
      rwa [dist_eq_norm] at k
    refine ⟨δ,hδ,fun t ht d => ?_⟩
    rw [Real.dist_eq] at d
    rcases lt_trichotomy s t with l|l|l
    · rw [dist_eq_norm]
      exact gap hs l ((le_abs_self _).trans_lt d)
    · rw [l,dist_self]
      exact hε
    rw [dist_comm,dist_eq_norm]
    exact gap ht l ((le_abs_self _).trans_lt (by rwa [abs_sub_comm]))
  have e : (fun s => power T s x) = fun s => power T (max s 0) x := by
    funext s
    rcases le_total s 0 with h|h
    · rw [max_eq_right h,power_neg h,power_neg le_rfl]
    rw [max_eq_left h]
  rw [e]
  exact on.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0

/-- The powers of an injective positive operator, as a semigroup. -/
def powers (p : T.IsPositive) (c : ‖T‖ ≤ 1) (inj : Function.Injective T) : Flow E where
  T := power T
  zero x := by
    rw [power_neg le_rfl]
    rfl
  add s t hs ht x := by
    rw [power_add hs ht]
    rfl
  symm s x y := by
    rcases lt_or_ge 0 s with h|h
    · rw [power_pos h]
      exact (PositiveStep.flow_positive T s).inner_left_eq_inner_right x y
    rw [power_neg h]
    rfl
  strong := power_strong p c inj

/-! ## The Hamiltonian -/

/-- T = e^(-A). The operator A is the generator of a strongly continuous semigroup of
symmetric operators whose value at time 1 is T. -/
def Generates (A : E →ₗ.[ℂ] E) (T : E →L[ℂ] E) : Prop :=
  ∃ F : Flow E, H F = A ∧ F.T 1 = T

/-- **A positive contraction is e^(-A) for some A exactly when it is injective.** -/
theorem generates_iff (p : T.IsPositive) (c : ‖T‖ ≤ 1) :
    (∃ A, Generates A T) ↔ Function.Injective T := by
  constructor
  · rintro ⟨_,F,_,e⟩
    refine (injective_iff_map_eq_zero T).mpr fun x hx => ?_
    -- a zero at time 1 is a zero at the times 2^(-k)
    have z (k : ℕ) : F.T ((1/2)^k) x = 0 := by
      induction k with
      | zero => rwa [pow_zero,e]
      | succ k ih =>
        have a := twice F (s := (1/2)^(k+1)) (by positivity)
        rw [show (1/2 : ℝ)^(k+1) + (1/2)^(k+1) = (1/2)^k by ring] at a
        have b : ⟪F.T ((1/2)^(k+1)) x,F.T ((1/2)^(k+1)) x⟫_ℂ = 0 := by
          rw [F.symm,← mul_apply_eq_comp,a,ih,inner_zero_right]
        exact inner_self_eq_zero.mp b
    have l : Tendsto (fun k : ℕ => F.T ((1/2)^k) x) atTop (𝓝 (F.T 0 x)) :=
      ((F.strong x).tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    simp only [z,F.zero] at l
    exact tendsto_nhds_unique l tendsto_const_nhds |>.symm ▸ rfl
  exact fun inj => ⟨_,powers p c inj,rfl,(power_pos one_pos).trans (PositiveStep.flow_one p)⟩

namespace Generates
variable {A B : E →ₗ.[ℂ] E}

/-- **There is only one such operator.** -/
theorem unique (a : Generates A T) (b : Generates B T) : A = B := by
  obtain ⟨F,rfl,e⟩ := a
  obtain ⟨G,rfl,f⟩ := b
  exact same_generator fun s hs => determined (e.trans f.symm) hs

theorem self_adjoint (a : Generates A T) : IsSelfAdjoint A := by
  obtain ⟨F,rfl,_⟩ := a
  exact HeatGenerator.self_adjoint F

/-- The operator T is e^(-A) for only one A, and it is also determined by A. -/
theorem step_unique {S : E →L[ℂ] E} (a : Generates A T) (b : Generates A S) : T = S := by
  obtain ⟨F,e,rfl⟩ := a
  obtain ⟨G,f,rfl⟩ := b
  exact same_flow (e.trans f.symm) zero_le_one

theorem step_positive (a : Generates A T) : T.IsPositive := by
  obtain ⟨F,_,rfl⟩ := a
  exact positive F zero_le_one

/-- For a contraction T the generator is that of the powers of T. -/
theorem exists_powers (a : Generates A T) (c : ‖T‖ ≤ 1) :
    ∃ (p : T.IsPositive) (inj : Function.Injective T), H (powers p c inj) = A := by
  have p := a.step_positive
  have inj := (generates_iff p c).mp ⟨A,a⟩
  exact ⟨p,inj,unique ⟨powers p c inj,rfl,(power_pos one_pos).trans (PositiveStep.flow_one p)⟩ a⟩

/-- The energy is nonnegative. -/
theorem nonneg (a : Generates A T) (c : ‖T‖ ≤ 1) {x y : E} (h : (x,y) ∈ A.graph) :
    0 ≤ (⟪x,y⟫_ℂ).re := by
  obtain ⟨p,inj,rfl⟩ := a.exists_powers c
  have b := EuclideanDecay.form_bound (heat (powers p c inj)) (Ω := 0) (D := Set.univ) (Δ := 0)
    ⟨fun x _ => inner_zero_left x,fun x _ => subset_closure (Set.mem_univ x)⟩ (fun x _ =>
      ⟨‖x‖ * ‖x‖,fun t _ => by
        rw [neg_zero,zero_mul,Real.exp_zero,mul_one]
        exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (power_norm p c t x) (norm_nonneg _)))⟩) h (inner_zero_left x)
  rwa [zero_mul] at b

section
variable {Ω : E} (n : ‖Ω‖ = 1) (fix : T Ω = Ω)
include n fix

theorem power_fixed (p : T.IsPositive) (c : ‖T‖ ≤ 1) (t : ℝ) : power T t Ω = Ω := by
  rcases lt_or_ge 0 t with h|h
  · rw [power_pos h]
    exact PositiveStep.flow_fixed p c n fix h
  rw [power_neg h]
  rfl

/-- A vector fixed by T has energy zero. -/
theorem vacuum (a : Generates A T) (c : ‖T‖ ≤ 1) : (Ω,0) ∈ A.graph := by
  obtain ⟨p,inj,rfl⟩ := a.exists_powers c
  exact invariant _ (power_fixed n fix p c)

/-- **The mass is the lowest energy above the vacuum.** Orthogonally to Ω the bound
T ≤ e^(-m) is equivalent to A ≥ m. -/
theorem mass_iff (a : Generates A T) (c : ‖T‖ ≤ 1) (m : ℝ) :
    (∀ ψ, ⟪Ω,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖) ↔
      ∀ x y : E, (x,y) ∈ A.graph → ⟪Ω,x⟫_ℂ = 0 → m * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re := by
  obtain ⟨p,inj,rfl⟩ := a.exists_powers c
  have v := power_fixed n fix p c
  constructor
  · intro g
    refine (HeatGenerator.gap (powers p c inj) (d := m) n v fun x o t ht => ?_).2.1
    change ‖power T t x‖ ≤ _
    rcases ht.eq_or_lt with z|z
    · rw [← z,mul_zero,Real.exp_zero,one_mul]
      exact power_norm p c 0 x
    rw [power_pos z,Real.exp_mul]
    exact PositiveStep.flow_gap p c fix (Real.exp_pos _).le g z o
  intro g ψ o
  have b := decay (F := powers p c inj) n v g zero_le_one o
  rw [mul_one] at b
  have e : (powers p c inj).T 1 = T := (power_pos one_pos).trans (PositiveStep.flow_one p)
  rwa [e] at b

/-- With such a bound the generator has no spectrum in the interval (0,m). -/
theorem clear (a : Generates A T) (c : ‖T‖ ≤ 1) {m : ℝ}
    (g : ∀ ψ, ⟪Ω,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖) :
    ∀ r ∈ Set.Ioo 0 m, (r:ℂ) ∉ EuclideanGap.spectrum A := by
  obtain ⟨p,inj,rfl⟩ := a.exists_powers c
  refine (HeatGenerator.gap (powers p c inj) (d := m) n (power_fixed n fix p c)
    fun x o t ht => ?_).2.2
  change ‖power T t x‖ ≤ _
  rcases ht.eq_or_lt with z|z
  · rw [← z,mul_zero,Real.exp_zero,one_mul]
    exact power_norm p c 0 x
  rw [power_pos z,Real.exp_mul]
  exact PositiveStep.flow_gap p c fix (Real.exp_pos _).le g z o

end

end Generates

/-! ## A step which lives on a subspace -/

/-- T = e^(-A) on the subspace K on which A acts. -/
def GeneratesOn {K : Submodule ℂ E} (A : K →ₗ.[ℂ] K) (T : E →L[ℂ] E) : Prop :=
  ∃ S : K →L[ℂ] K, (∀ ψ : K, (S ψ : E) = T ψ) ∧ ∃ F : Flow K, H F = A ∧ F.T 1 = S

section
variable {K : Submodule ℂ E} [CompleteSpace K]

omit [CompleteSpace E] in
/-- Restriction of a positive contraction to a subspace which contains its range. -/
theorem restrict (p : T.IsPositive) (c : ‖T‖ ≤ 1) (into : ∀ ψ, T ψ ∈ K) :
    ∃ S : K →L[ℂ] K, (∀ ψ : K, (S ψ : E) = T ψ) ∧ S.IsPositive ∧ ‖S‖ ≤ 1 := by
  let S : K →L[ℂ] K := (T.comp K.subtypeL).codRestrict K fun ψ => into ψ
  have e (ψ : K) : (S ψ : E) = T ψ := rfl
  refine ⟨S,e,ContinuousLinearMap.isPositive_def'.mpr
    ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => ?_,fun x => ?_⟩,
    S.opNorm_le_bound zero_le_one fun ψ => ?_⟩
  · change ⟪(S x : E),(y : E)⟫_ℂ = ⟪(x : E),(S y : E)⟫_ℂ
    rw [e,e]
    exact p.inner_left_eq_inner_right _ _
  · exact p.re_inner_nonneg_left (x : E)
  change ‖(S ψ : E)‖ ≤ 1 * ‖(ψ : E)‖
  rw [e]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right c (norm_nonneg _))

omit [CompleteSpace E] in
/-- **There is exactly one A with T = e^(-A) on K**, if T maps into K and kills no other vector
of K than zero. -/
theorem generates_on (p : T.IsPositive) (c : ‖T‖ ≤ 1) (into : ∀ ψ, T ψ ∈ K)
    (inj : ∀ ψ ∈ K, T ψ = 0 → ψ = 0) : ∃! A : K →ₗ.[ℂ] K, GeneratesOn A T := by
  obtain ⟨S,e,q,d⟩ := restrict p c into
  have i : Function.Injective S := (injective_iff_map_eq_zero S).mpr fun ψ h =>
    Subtype.ext (inj ψ ψ.2 (by rw [← e,h]; rfl))
  obtain ⟨A,F,hF,h1⟩ := (generates_iff q d).mpr i
  refine ⟨A,⟨S,e,F,hF,h1⟩,?_⟩
  rintro B ⟨S',e',G,hG,h2⟩
  have k : S' = S := ContinuousLinearMap.ext fun ψ => Subtype.ext ((e' ψ).trans (e ψ).symm)
  exact Generates.unique ⟨G,hG,h2.trans k⟩ ⟨F,hF,h1⟩

namespace GeneratesOn
variable {A : K →ₗ.[ℂ] K}

omit [CompleteSpace E] [CompleteSpace K] in
theorem small {S : K →L[ℂ] K} (e : ∀ ψ : K, (S ψ : E) = T ψ) (c : ‖T‖ ≤ 1) : ‖S‖ ≤ 1 :=
  S.opNorm_le_bound zero_le_one fun ψ => by
    change ‖(S ψ : E)‖ ≤ 1 * ‖(ψ : E)‖
    rw [e]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right c (norm_nonneg _))

omit [CompleteSpace E] in
/-- The Hamiltonian is self-adjoint. -/
theorem self_adjoint (a : GeneratesOn A T) : IsSelfAdjoint A := by
  obtain ⟨_,_,F,rfl,_⟩ := a
  exact HeatGenerator.self_adjoint F

omit [CompleteSpace E] in
/-- Its energies are nonnegative. -/
theorem nonneg (a : GeneratesOn A T) (c : ‖T‖ ≤ 1) {x y : K} (h : (x,y) ∈ A.graph) :
    0 ≤ (⟪x,y⟫_ℂ).re := by
  obtain ⟨S,e,g⟩ := a
  exact Generates.nonneg (T := S) g (small e c) h

section
variable {Ω : K} (n : ‖(Ω : E)‖ = 1) (fix : T Ω = Ω)
include n fix

omit [CompleteSpace E] in
/-- The vacuum has energy zero. -/
theorem vacuum (a : GeneratesOn A T) (c : ‖T‖ ≤ 1) : (Ω,0) ∈ A.graph := by
  obtain ⟨S,e,g⟩ := a
  exact Generates.vacuum (T := S) n (Subtype.ext ((e Ω).trans fix)) g (small e c)

/-- **The mass is the lowest energy above the vacuum.** The bound on the left is for all
vectors of the large space which are orthogonal to the vacuum. -/
theorem mass_iff (a : GeneratesOn A T) (s : IsSelfAdjoint T) (c : ‖T‖ ≤ 1)
    (into : ∀ ψ, T ψ ∈ K) (m : ℝ) :
    (∀ ψ, ⟪(Ω : E),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖) ↔
      ∀ x y : K, (x,y) ∈ A.graph → ⟪Ω,x⟫_ℂ = 0 → m * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re := by
  obtain ⟨S,e,g⟩ := a
  refine Iff.trans ?_ (Generates.mass_iff (T := S) n (Subtype.ext ((e Ω).trans fix)) g
    (small e c) m)
  constructor
  · intro b ψ o
    change ‖(S ψ : E)‖ ≤ _ * ‖(ψ : E)‖
    rw [e]
    exact b ψ o
  intro b ψ o
  -- T does not see the part of ψ orthogonal to K
  let φ := K.orthogonalProjectionOnto ψ
  have w : ψ - φ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal ψ
  have z : T (ψ - φ) = 0 := by
    refine ext_inner_left ℂ fun χ => ?_
    rw [inner_zero_right]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp s χ (ψ - φ)).symm.trans
      ((Submodule.mem_orthogonal _ _).mp w _ (into χ))
  have k : T ψ = T φ := by
    rw [map_sub] at z
    exact sub_eq_zero.mp z
  have o' : ⟪Ω,φ⟫_ℂ = 0 := by
    have q := (Submodule.mem_orthogonal _ _).mp w _ Ω.2
    rw [inner_sub_right,o,zero_sub,neg_eq_zero] at q
    exact q
  have l := b φ o'
  change ‖(S φ : E)‖ ≤ _ * ‖(φ : E)‖ at l
  rw [e] at l
  rw [k]
  exact l.trans (mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le ψ)
    (Real.exp_pos _).le)

omit [CompleteSpace E] in
/-- With such a bound there is no spectrum between 0 and m. -/
theorem clear (a : GeneratesOn A T) (c : ‖T‖ ≤ 1) {m : ℝ}
    (g : ∀ ψ, ⟪(Ω : E),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖) :
    ∀ r ∈ Set.Ioo 0 m, (r:ℂ) ∉ EuclideanGap.spectrum A := by
  obtain ⟨S,e,h⟩ := a
  refine Generates.clear (T := S) n (Subtype.ext ((e Ω).trans fix)) h (small e c) fun ψ o => ?_
  change ‖(S ψ : E)‖ ≤ _ * ‖(ψ : E)‖
  rw [e]
  exact g ψ o

end
end GeneratesOn
end

end
end
end Theory.PositiveHeat
