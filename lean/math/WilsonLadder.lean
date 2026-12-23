import math.WilsonLetters

/-!
# The heat kernel of one link maps the polynomials onto themselves

Let K b(y) = ∫ b(u) exp(β Re tr ρ(u y⁻¹)/N) dν(u) for functions b on the group. The span of the
products of n letters (the constant 1 and the parts of the matrix entries) is finite-dimensional
and invariant under translations, so K maps it to itself. For β > 0 the kernel is strictly positive
definite on this space: each product v of n letters satisfies v ⊗ v ≤ (1 + Re tr/N)ⁿ, and this
power is one term of the exponential series. So K is injective there, hence onto (`onto`).
-/

set_option autoImplicit false

namespace Theory.WilsonRail
open Filter Topology MeasureTheory Theory.WilsonTransfer
open scoped Pointwise
noncomputable section

variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N] (R : Colour G N)

/-- The normalized part k of ρ as a continuous function. -/
def toneMap (k : N × N × Bool) : C(G,ℝ) := ⟨tone R k,tone_cont R k⟩

/-- The constant 1 and the parts of the matrix entries. -/
def notes : Set C(G,ℝ) := insert 1 (Set.range (toneMap R))

/-- The combinations of products of n letters. -/
def tunes (n : ℕ) : Submodule ℝ C(G,ℝ) := Submodule.span ℝ (notes R) ^ n

theorem tunes_span (n : ℕ) : tunes R n = Submodule.span ℝ (notes R ^ n) :=
  Submodule.span_pow _ _

instance tunes_finite (n : ℕ) : FiniteDimensional ℝ (tunes R n) := by
  have f : (notes R).Finite := (Set.finite_range _).insert _
  exact Module.Finite.iff_fg.mpr ((Submodule.fg_span f).pow n)

theorem word_tunes {p : C(G,ℝ)} (hp : p ∈ Submonoid.closure (Set.range (toneMap R))) :
    ∃ n, p ∈ tunes R n := by
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    refine ⟨1,?_⟩
    rw [tunes,pow_one]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ hp)
  | one => exact ⟨0,by rw [tunes,pow_zero]; exact Submodule.one_le.mp le_rfl⟩
  | mul p q _ _ a b =>
    obtain ⟨n,hn⟩ := a
    obtain ⟨m,hm⟩ := b
    exact ⟨n+m,by rw [tunes,pow_add]; exact Submodule.mul_mem_mul hn hm⟩

/-- The polynomials are functions of the matrix. -/
theorem tunes_fiber {n : ℕ} {b : C(G,ℝ)} (hb : b ∈ tunes R n) {x y : G} (h : R.ρ x = R.ρ y) :
    b x = b y := by
  have a : ∀ n : ℕ, ∀ v ∈ notes R ^ n, v x = v y := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rw [pow_zero,Set.mem_one] at hv
      rw [hv]
      rfl
    | succ n ih =>
      intro v hv
      rw [pow_succ,Set.mem_mul] at hv
      obtain ⟨p,hp,q,hq,rfl⟩ := hv
      have k : q x = q y := by
        rcases Set.mem_insert_iff.mp hq with rfl | ⟨k,rfl⟩
        · rfl
        change tone R k x = tone R k y
        rw [tone,tone,h]
      rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,ih p hp,k]
  rw [tunes_span] at hb
  induction hb using Submodule.span_induction with
  | mem v hv => exact a n v hv
  | zero => rfl
  | add p q _ _ a b => exact congrArg₂ (· + ·) a b
  | smul c p _ a => exact congrArg (c * ·) a

/-! ## Domination by the plaquette -/

theorem notes_under [Nonempty N] (n : ℕ) : ∀ v ∈ notes R ^ n,
    Squares fun x y : G => (1 + R.trace (x * y⁻¹))^n - v x * v y := by
  classical
  have t : Squares fun x y : G => R.trace (x * y⁻¹) :=
    R.squares (u := fun x : G => x) continuous_id
  have A : Squares fun x y : G => 1 + R.trace (x * y⁻¹) :=
    (Squares.constant zero_le_one).add t
  induction n with
  | zero =>
    intro v hv
    rw [pow_zero,Set.mem_one] at hv
    subst hv
    simp only [pow_zero,ContinuousMap.one_apply,mul_one,sub_self]
    exact Squares.constant le_rfl
  | succ n ih =>
    intro v hv
    rw [pow_succ,Set.mem_mul] at hv
    obtain ⟨p,hp,q,hq,rfl⟩ := hv
    have one : Squares fun x y : G => 1 + R.trace (x * y⁻¹) - q x * q y := by
      rcases Set.mem_insert_iff.mp hq with rfl | ⟨k,rfl⟩
      · convert t using 3
        simp
      have s := Squares.sum (Finset.univ.erase k) (fun k x y => tone R k x * tone R k y)
        fun k => Squares.basic (tone R k) (tone_cont R k)
      convert (Squares.constant zero_le_one).add s using 3 with x y
      rw [trace_tones R x,← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      change 1 + (tone R k x * tone R k y + _) - tone R k x * tone R k y = _
      ring
    convert ((A.power n).mul one).add ((Squares.basic q q.continuous).mul (ih p hp)) using 3
    simp only [ContinuousMap.mul_apply]
    ring

/-! ## The heat kernel -/

variable [IsTopologicalGroup G]

/-- Translation of the argument. -/
def slide (u : G) : C(G,ℝ) →ₐ[ℝ] C(G,ℝ) :=
  ContinuousMap.compRightAlgHom ℝ ℝ ⟨fun y => u * y,continuous_const.mul continuous_id⟩

theorem slide_tunes (u : G) {n : ℕ} {b : C(G,ℝ)} (hb : b ∈ tunes R n) :
    slide u b ∈ tunes R n := by
  have one : Submodule.map (slide u).toLinearMap (Submodule.span ℝ (notes R)) ≤
      Submodule.span ℝ (notes R) := by
    rw [Submodule.map_span,Submodule.span_le]
    rintro _ ⟨v,hv,rfl⟩
    have m (k) : toneMap R k ∈ Submodule.span ℝ (notes R) :=
      Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k,rfl⟩)
    rcases Set.mem_insert_iff.mp hv with rfl | ⟨⟨i,j,s⟩,rfl⟩
    · change slide u 1 ∈ _
      rw [map_one]
      exact Submodule.subset_span (Set.mem_insert _ _)
    cases s
    · have e : slide u (toneMap R (i,j,false)) = ∑ l, ((R.ρ u i l).re • toneMap R (l,j,false) +
          (R.ρ u i l).im • toneMap R (l,j,true)) := by
        ext y
        simp only [ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.add_apply,
          ContinuousMap.smul_apply,smul_eq_mul]
        change tone R _ (u * y) = ∑ l, (_ * tone R _ y + _ * tone R _ y)
        simp only [tone,part,map_mul,Matrix.mul_apply,Complex.im_sum,Complex.mul_im,
          Finset.mul_sum,Bool.false_eq_true,if_false,if_true]
        exact Finset.sum_congr rfl fun l _ => by ring
      change slide u (toneMap R (i,j,false)) ∈ _
      rw [e]
      exact Submodule.sum_mem _ fun l _ => Submodule.add_mem _ (Submodule.smul_mem _ _ (m _))
        (Submodule.smul_mem _ _ (m _))
    have e : slide u (toneMap R (i,j,true)) = ∑ l, ((R.ρ u i l).re • toneMap R (l,j,true) -
        (R.ρ u i l).im • toneMap R (l,j,false)) := by
      ext y
      simp only [ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.sub_apply,
        ContinuousMap.smul_apply,smul_eq_mul]
      change tone R _ (u * y) = ∑ l, (_ * tone R _ y - _ * tone R _ y)
      simp only [tone,part,map_mul,Matrix.mul_apply,Complex.re_sum,Complex.mul_re,
        Finset.mul_sum,Bool.false_eq_true,if_false,if_true]
      exact Finset.sum_congr rfl fun l _ => by ring
    change slide u (toneMap R (i,j,true)) ∈ _
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.sub_mem _ (Submodule.smul_mem _ _ (m _))
      (Submodule.smul_mem _ _ (m _))
  have p : ∀ n : ℕ, Submodule.map (slide u).toLinearMap (tunes R n) ≤ tunes R n := by
    intro n
    induction n with
    | zero =>
      rw [tunes,pow_zero,Submodule.map_one]
    | succ n ih =>
      rw [tunes,pow_succ,Submodule.map_mul]
      exact mul_le_mul' ih one
  exact p n ⟨b,hb,rfl⟩

variable [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [Nonempty N] (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

/-- The integral operator with the weight of one plaquette. -/
def warm (β : ℝ) : C(G,ℝ) →ₗ[ℝ] C(G,ℝ) where
  toFun b := ⟨fun y => ∫ u, b u * Real.exp (β * R.trace (u * y⁻¹)) ∂ν,
    average_cont ν (f := fun y u => b u * Real.exp (β * R.trace (u * y⁻¹)))
      ((b.continuous.comp continuous_snd).mul ((R.cont_trace.comp
        (continuous_snd.mul continuous_fst.inv)).const_mul β).rexp)⟩
  map_add' a b := by
    have ct := R.cont_trace
    have i (b : C(G,ℝ)) (y : G) : Integrable (fun u => b u * Real.exp (β * R.trace (u * y⁻¹))) ν :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    ext y
    change ∫ u, (a u + b u) * _ ∂ν = ∫ u, a u * _ ∂ν + ∫ u, b u * _ ∂ν
    simp only [add_mul]
    exact integral_add (i a y) (i b y)
  map_smul' c b := by
    ext y
    change ∫ u, (c * b u) * _ ∂ν = c * ∫ u, b u * _ ∂ν
    simp only [mul_assoc]
    exact integral_const_mul _ _

omit [Nonempty N] in
theorem warm_apply (β : ℝ) (b : C(G,ℝ)) (y : G) :
    warm R ν β b y = ∫ u, b u * Real.exp (β * R.trace (u * y⁻¹)) ∂ν := rfl

omit [Nonempty N] in
theorem warm_tunes (β : ℝ) {n : ℕ} {b : C(G,ℝ)} (hb : b ∈ tunes R n) :
    warm R ν β b ∈ tunes R n := by
  have : ν.IsMulRightInvariant := Theory.WilsonLocal.haar_right ν
  have ct := R.cont_trace
  let f (u : G) : C(G,ℝ) := Real.exp (β * R.trace u) • slide u b
  have cs : Continuous fun u : G => slide u b :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (b.continuous.comp (continuous_fst.mul continuous_snd))
  have cf : Continuous f := ((ct.const_mul β).rexp).smul cs
  have i : Integrable f ν :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have m : ∫ u, f u ∂ν ∈ (tunes R n : Set C(G,ℝ)) :=
    (tunes R n).convex.integral_mem (tunes R n).closed_of_finiteDimensional
      (Eventually.of_forall fun u => Submodule.smul_mem _ _ (slide_tunes R u hb)) i
  have e : warm R ν β b = ∫ u, f u ∂ν := by
    ext y
    have a := ((ContinuousMap.evalCLM ℝ y).integral_comp_comm i).symm
    change (∫ u, f u ∂ν) y = ∫ u, f u y ∂ν at a
    rw [a,warm_apply,← integral_mul_right_eq_self (μ := ν) _ y]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    change b (u * y) * Real.exp (β * R.trace (u * y * y⁻¹)) = Real.exp (β * R.trace u) * b (u * y)
    rw [mul_inv_cancel_right,mul_comm]
  rw [e]
  exact m

theorem warm_injective {β : ℝ} (hβ : 0 < β) {n : ℕ} {b : C(G,ℝ)} (hb : b ∈ tunes R n)
    (z : warm R ν β b = 0) : b = 0 := by
  have ct := R.cont_trace
  let A (x y : G) : ℝ := 1 + R.trace (x * y⁻¹)
  have sA : Squares A := (Squares.constant zero_le_one).add
    (R.squares (u := fun x : G => x) continuous_id)
  have s0 : Squares fun _ _ : G => (0:ℝ) := Squares.constant le_rfl
  have cb := b.continuous
  have int {f : G × G → ℝ} (h : Continuous f) : Integrable f (ν.prod ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have full : ∫ p : G × G, b p.1 * b p.2 * (Real.exp (β * A p.1 p.2) * Real.exp 0)
      ∂ν.prod ν = 0 := by
    rw [integral_prod _ (int (by simp only [A]; fun_prop))]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    have a : warm R ν β b x = 0 := by rw [z]; rfl
    have e (y : G) : b x * b y * (Real.exp (β * A x y) * Real.exp 0) =
        b x * Real.exp β * (b y * Real.exp (β * R.trace (y * x⁻¹))) := by
      have q : R.trace (x * y⁻¹) = R.trace (y * x⁻¹) := by
        rw [← R.inverse,mul_inv_rev,inv_inv]
      simp only [A]
      rw [q,Real.exp_zero,mul_add,mul_one,Real.exp_add]
      ring
    change ∫ y, b x * b y * (Real.exp (β * A x y) * Real.exp 0) ∂ν = 0
    simp only [e]
    rw [integral_const_mul,← warm_apply,a,mul_zero]
  have t := (sA.scale hβ.le).term_le ν s0 n cb
  rw [full] at t
  have pn : 0 < β^n / (Nat.factorial n : ℝ) :=
    div_pos (pow_pos hβ n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have low : ∫ p : G × G, b p.1 * b p.2 * (A p.1 p.2 ^ n * Real.exp 0) ∂ν.prod ν ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := β^n / (Nat.factorial n : ℝ)) ?_ pn
    refine le_of_eq_of_le ?_ t
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [mul_pow]
    ring
  have null : ∀ v ∈ notes R ^ n, ∫ x, b x * v x ∂ν = 0 := by
    intro v hv
    have w := (notes_under R n v hv).weighted ν s0 cb
    have cv := v.continuous
    have cA : Continuous fun p : G × G => A p.1 p.2 := sA.cont
    have e : ∫ p : G × G, b p.1 * b p.2 * ((A p.1 p.2 ^ n - v p.1 * v p.2) * Real.exp 0)
        ∂ν.prod ν = ∫ p : G × G, b p.1 * b p.2 * (A p.1 p.2 ^ n * Real.exp 0) ∂ν.prod ν -
          (∫ x, b x * v x ∂ν) * ∫ x, b x * v x ∂ν := by
      rw [← integral_prod_mul,← integral_sub (int (by fun_prop)) (int (by fun_prop))]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [Real.exp_zero]
      ring
    have w' : 0 ≤ ∫ p : G × G, b p.1 * b p.2 * ((A p.1 p.2 ^ n - v p.1 * v p.2) * Real.exp 0)
        ∂ν.prod ν := w
    rw [e] at w'
    exact mul_self_eq_zero.mp (le_antisymm (by linarith only [w',low]) (mul_self_nonneg _))
  have all : ∀ v ∈ tunes R n, ∫ x, b x * v x ∂ν = 0 := by
    intro v hv
    rw [tunes_span] at hv
    have i (f : C(G,ℝ)) : Integrable (fun x => b x * f x) ν :=
      (cb.mul f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    induction hv using Submodule.span_induction with
    | mem v hv => exact null v hv
    | zero => simp
    | add p q _ _ a c =>
      simp only [ContinuousMap.add_apply,mul_add]
      rw [integral_add (i p) (i q),a,c,add_zero]
    | smul c p _ a =>
      simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm _ c]
      rw [integral_const_mul,a,mul_zero]
  have sq := all b hb
  have ae := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (b x))
    ((cb.mul cb).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp sq
  have eq := (Continuous.ae_eq_iff_eq ν (cb.mul cb) continuous_const).mp ae
  exact ContinuousMap.ext fun x => mul_self_eq_zero.mp (congrFun eq x)

/-- **The heat kernel maps the polynomials onto the polynomials.** -/
theorem onto {β : ℝ} (hβ : 0 < β) {p : C(G,ℝ)}
    (hp : p ∈ Submonoid.closure (Set.range (toneMap R))) :
    ∃ b : C(G,ℝ), (∀ x y, R.ρ x = R.ρ y → b x = b y) ∧ warm R ν β b = p := by
  obtain ⟨n,hn⟩ := word_tunes R hp
  let K : tunes R n →ₗ[ℝ] tunes R n := (warm R ν β).restrict fun _ hb => warm_tunes R ν β hb
  have inj : Function.Injective K := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro b hb
    exact Subtype.ext (warm_injective R ν hβ b.2 (congrArg Subtype.val hb))
  obtain ⟨b,hb⟩ := (LinearMap.injective_iff_surjective.mp inj) ⟨p,hn⟩
  exact ⟨b.1,fun x y h => tunes_fiber R b.2 h,congrArg Subtype.val hb⟩

end
end Theory.WilsonRail
