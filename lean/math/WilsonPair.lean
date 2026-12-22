import math.WilsonSlabs

/-!
# Two squares coupled along time are never independent

Take two copies of the four links of a square. Couple each link to its copy by the
Wilson weight exp(-β(1-χ)). For every β > 0 the characters of the two squares are
strictly correlated, unless the representation is trivial.

The coupling is a kernel. Its Taylor terms are sums of products f(x) f(y), so the
fourth term alone gives a lower bound. That term contains the product of the four
link characters, which sees every product of four matrix entries. The character of
the square is a sum of such products.
-/

set_option autoImplicit false

namespace Theory.WilsonPair
open Filter Topology MeasureTheory Real Finset Theory.WilsonTransfer Theory.WilsonSlabs
noncomputable section

/-! ## One Taylor term bounds an exponential kernel from below -/

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ] {K Q : X → X → ℝ}

theorem kernel_int {f : X × X → ℝ} (h : Continuous f) : Integrable f (μ.prod μ) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Removing a sum of squares lowers the quadratic form. -/
theorem form_mono {F : X → ℝ} (hf : Continuous F) (hq : Continuous fun p : X × X => Q p.1 p.2)
    (hk : Continuous fun p : X × X => K p.1 p.2) (h : Squares fun x y => K x y - Q x y) :
    ∫ p : X × X, F p.1 * F p.2 * Q p.1 p.2 ∂μ.prod μ ≤
      ∫ p : X × X, F p.1 * F p.2 * K p.1 p.2 ∂μ.prod μ := by
  have s := ((Squares.basic F hf).mul h).positive μ
  have c : Continuous fun p : X × X => F p.1 * F p.2 :=
    (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  simp only [mul_sub] at s
  rw [integral_sub (kernel_int μ (f := fun p => F p.1 * F p.2 * K p.1 p.2) (c.mul hk))
    (kernel_int μ (f := fun p => F p.1 * F p.2 * Q p.1 p.2) (c.mul hq))] at s
  exact sub_nonneg.mp s

theorem exp_term (h : Squares K) {F : X → ℝ} (hf : Continuous F) (n : ℕ) :
    ∫ p : X × X, F p.1 * F p.2 * (K p.1 p.2 ^ n / (Nat.factorial n : ℝ)) ∂μ.prod μ ≤
      ∫ p : X × X, F p.1 * F p.2 * exp (K p.1 p.2) ∂μ.prod μ := by
  have c : Continuous fun p : X × X => F p.1 * F p.2 :=
    (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  have s (m : ℕ) : Continuous fun p : X × X => WilsonTransfer.series m (K p.1 p.2) :=
    (h.series m).cont
  let B := fun p : X × X => |F p.1 * F p.2| * exp |K p.1 p.2|
  have b : Continuous B := c.abs.mul h.cont.abs.rexp
  have v : Tendsto (fun m => ∫ p : X × X, F p.1 * F p.2 * WilsonTransfer.series m (K p.1 p.2)
      ∂μ.prod μ) atTop (𝓝 (∫ p : X × X, F p.1 * F p.2 * exp (K p.1 p.2) ∂μ.prod μ)) := by
    refine tendsto_integral_of_dominated_convergence B
      (fun m => (c.mul (s m)).aestronglyMeasurable) (kernel_int μ b)
      (fun m => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (series_le m _) (abs_nonneg _)
    exact ((series_exp _).tendsto_sum_nat).const_mul _
  refine ge_of_tendsto v ?_
  filter_upwards [eventually_gt_atTop n] with m hm
  refine form_mono μ (Q := fun x y => K x y ^ n / (Nat.factorial n : ℝ))
    (K := fun x y => WilsonTransfer.series m (K x y)) hf ((h.cont.pow n).div_const _) (s m) ?_
  have e : (fun x y => WilsonTransfer.series m (K x y) - K x y ^ n / (Nat.factorial n : ℝ)) =
      fun x y => ∑ i ∈ (range m).erase n, K x y ^ i / (Nat.factorial i : ℝ) := by
    funext x y
    rw [WilsonTransfer.series,← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hm),
      add_sub_cancel_left]
  rw [e]
  refine Squares.sum _ (fun i x y => K x y ^ i / (Nat.factorial i : ℝ)) fun i => ?_
  simp only [div_eq_inv_mul]
  exact (h.power i).scale (by positivity)

end

/-! ## The square -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

/-- Four links of a square, in the order used by a plaquette. -/
abbrev Edges (G : Type) := Fin 4 → G

/-- The holonomy around the square. -/
def square {G : Type} [Group G] (x : Edges G) : G := x 0 * x 1 * (x 2)⁻¹ * (x 3)⁻¹

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem square_cont : Continuous (square (G := G)) := by
  unfold square
  fun_prop

/-- Normalized Haar measure on the four links. -/
abbrev haar4 : Measure (Edges G) := Measure.pi fun _ => ν

/-- Joint weight of two functions of the squares, coupled along time. -/
def tube (f g : C(G,ℝ)) : ℝ :=
  ∫ p : Edges G × Edges G, f (square p.1) * g (square p.2) * R.kernel β p.1 p.2
    ∂(haar4 ν).prod (haar4 ν)

/-- The normalized character as a continuous function. -/
def character : C(G,ℝ) := ⟨R.trace,R.cont_trace⟩

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem kernel_shift (x y : Edges G) : R.kernel β x y = R.kernel β 1 (y * x⁻¹) := by
  unfold Colour.kernel Colour.interaction
  simp only [Pi.one_apply,Pi.mul_apply,Pi.inv_apply,mul_inv_rev,inv_inv,one_mul]

omit [T2Space G] [Nonempty N] in
/-- The total weight does not depend on the first square. -/
theorem kernel_mass (x : Edges G) :
    ∫ y, R.kernel β x y ∂haar4 ν = ∫ y, R.kernel β 1 y ∂haar4 ν := by
  have r : (haar4 ν).IsMulRightInvariant := WilsonLocal.haar_right _
  simp only [kernel_shift R β x]
  exact integral_mul_right_eq_self (R.kernel β 1) x⁻¹

omit [T2Space G] [Nonempty N] in
theorem tube_left (f : C(G,ℝ)) : tube R ν β f 1 =
    (∫ x, f (square x) ∂haar4 ν) * ∫ y, R.kernel β 1 y ∂haar4 ν := by
  have c := square_cont (G := G)
  have k := R.kernel_cont (E := Fin 4) β
  unfold tube
  rw [integral_prod _ (kernel_int _ (by fun_prop)),← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ContinuousMap.one_apply,mul_one]
  rw [integral_const_mul,kernel_mass]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [BorelSpace G] [Nonempty N]
  [IsProbabilityMeasure ν] in
theorem tube_symm (f g : C(G,ℝ)) : tube R ν β f g = tube R ν β g f := by
  unfold tube
  rw [← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [R.symmetric β p.2 p.1,mul_comm (f _)]

omit [T2Space G] [Nonempty N] in
theorem tube_one : tube R ν β 1 1 = ∫ y, R.kernel β 1 y ∂haar4 ν := by
  rw [tube_left]
  simp

omit [T2Space G] [Nonempty N] [ν.IsHaarMeasure] in
theorem kernel_pos {E : Type} [Fintype E] (μ : Measure (E → G)) [IsProbabilityMeasure μ]
    (x : E → G) : 0 < ∫ y, R.kernel β x y ∂μ := by
  have k := R.kernel_cont (E := E) β
  have q : Continuous fun y : E → G => (x,y) := by fun_prop
  have c : Continuous fun y : E → G => R.kernel β x y := by
    simpa only [Function.comp_def] using k.comp q
  have p (y : E → G) : 0 < R.kernel β x y := by
    unfold Colour.kernel
    exact exp_pos _
  have i : Integrable (fun y => R.kernel β x y) μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have s : Function.support (fun y => R.kernel β x y) = Set.univ :=
    Set.eq_univ_of_forall fun y => (p y).ne'
  rw [integral_pos_iff_support_of_nonneg (fun y => (p y).le) i,s,measure_univ]
  exact one_pos

/-! ## Products of four matrix entries -/

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A product of one matrix entry from each link. -/
def entries (σ : RealColour G n) (J : Fin 4 → n × n) (x : Edges G) : ℝ :=
  ∏ i, σ.ρ (x i) (J i).1 (J i).2

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem entries_cont (σ : RealColour G n) (J : Fin 4 → n × n) : Continuous (entries σ J) :=
  continuous_finsetProd _ fun i _ => (continuous_apply _).comp ((continuous_apply _).comp
    (σ.cont.comp (continuous_apply i)))

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem links_entries (x y : Edges G) : ∏ i, R.trace (x i * (y i)⁻¹) =
    ((2 * (Fintype.card N : ℝ))⁻¹)^4 *
      ∑ J : Fin 4 → (N ⊕ N) × (N ⊕ N), entries (real R) J x * entries (real R) J y := by
  have t (a b : G) : R.trace (a * b⁻¹) = (2 * (Fintype.card N : ℝ))⁻¹ *
      ∑ q : (N ⊕ N) × (N ⊕ N), (real R).ρ a q.1 q.2 * (real R).ρ b q.1 q.2 := by
    rw [real_trace,map_mul,(real R).orth,div_eq_inv_mul,Fintype.sum_prod_type]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  simp only [t]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_univ_sum,Fintype.piFinset_univ]
  simp only [entries,Finset.prod_mul_distrib]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem square_entries (x : Edges G) : R.trace (square x) =
    (2 * (Fintype.card N : ℝ))⁻¹ * ∑ p : (N ⊕ N) × (N ⊕ N), ∑ q : (N ⊕ N) × (N ⊕ N),
      entries (real R) ![(p.1,q.1),(q.1,q.2),(p.2,q.2),(p.1,p.2)] x := by
  rw [real_trace,square,RealColour.trace_loop,div_eq_inv_mul]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
  simp only [entries,Fin.prod_univ_four]
  simp only [Matrix.cons_val]
  ring

/-! ## The square is Haar distributed -/

omit [T2Space G] [Nonempty N] [Fintype N] [DecidableEq N] in
theorem square_law (f : C(G,ℝ)) : ∫ x, f (square x) ∂haar4 ν = ∫ g, f g ∂ν := by
  have r : (haar4 ν).IsMulRightInvariant := WilsonLocal.haar_right _
  have r' : ν.IsMulRightInvariant := WilsonLocal.haar_right _
  have sc := square_cont (G := G)
  let s (g : G) : Edges G := Function.update 1 0 g
  have cs : Continuous s := continuous_const.update 0 continuous_id
  let H (g : G) (x : Edges G) := f (square (x * s g))
  have c : Continuous H.uncurry := f.continuous.comp
    (sc.comp (continuous_snd.mul (cs.comp continuous_fst)))
  have a (g : G) : ∫ x, H g x ∂haar4 ν = ∫ x, f (square x) ∂haar4 ν :=
    integral_mul_right_eq_self (fun x => f (square x)) (s g)
  have b (x : Edges G) : ∫ g, H g x ∂ν = ∫ g, f g ∂ν := by
    have e (g : G) : H g x = f (x 0 * (g * (x 1 * (x 2)⁻¹ * (x 3)⁻¹))) := by
      simp only [H,s,square,Pi.mul_apply]
      simp [mul_assoc]
    simp only [e]
    rw [integral_mul_right_eq_self (fun g => f (x 0 * g)) (x 1 * (x 2)⁻¹ * (x 3)⁻¹)]
    exact integral_mul_left_eq_self (fun g => f g) (x 0)
  have w := integral_integral_swap_of_hasCompactSupport (μ := ν) (ν := haar4 ν) (f := H) c
    (HasCompactSupport.of_compactSpace _)
  simp only [a,b,integral_const,probReal_univ,one_smul] at w
  exact w

/-- Mean of the normalized character. -/
def centre : ℝ := ∫ g, R.trace g ∂ν

/-- Variance of the normalized character under Haar measure. -/
def variance : ℝ := ∫ g, (R.trace g - centre R ν)^2 ∂ν

/-! ## Strict correlation -/

variable {β}

/-- The character with its mean removed. -/
def centred : C(G,ℝ) := ⟨fun g => R.trace g - centre R ν,R.cont_trace.sub continuous_const⟩

omit [T2Space G] in
/-- **The two squares are correlated, with an explicit lower bound.** Here N is the size of
the matrices. -/
theorem tube_floor (hβ : 0 ≤ β) :
    exp (-(4*β)) * (β^4 / 24) * ((2 * (Fintype.card N : ℝ))⁻¹)^6 * variance R ν ^ 2 ≤
      tube R ν β (centred R ν) (centred R ν) := by
  let ψ (x : Edges G) := centred R ν (square x)
  let d : ℝ := (2 * (Fintype.card N : ℝ))⁻¹
  have sc := square_cont (G := G)
  have hψ : Continuous ψ := (centred R ν).continuous.comp sc
  have ci {f : Edges G → ℝ} (h : Continuous f) : Integrable f (haar4 ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mean : ∫ x, ψ x ∂haar4 ν = 0 := by
    have i : Integrable (fun g => R.trace g) ν :=
      R.cont_trace.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (square_law ν (centred R ν)).trans ?_
    change ∫ g, (R.trace g - centre R ν) ∂ν = 0
    rw [integral_sub i (integrable_const _)]
    simp [centre]
  have var : ∫ x, ψ x * ψ x ∂haar4 ν = variance R ν := by
    refine (square_law ν (centred R ν * centred R ν)).trans ?_
    exact integral_congr_ae (Eventually.of_forall fun g => (sq _).symm)
  let a (J : Fin 4 → (N ⊕ N) × (N ⊕ N)) := ∫ x, ψ x * entries (real R) J x ∂haar4 ν
  let at4 (w : ((N ⊕ N) × (N ⊕ N)) × ((N ⊕ N) × (N ⊕ N))) : Fin 4 → (N ⊕ N) × (N ⊕ N) :=
    ![(w.1.1,w.2.1),(w.2.1,w.2.2),(w.1.2,w.2.2),(w.1.1,w.1.2)]
  have inj : Function.Injective at4 := by
    intro v w h
    have h1 := congrFun h 1
    have h3 := congrFun h 3
    exact Prod.ext h3 h1
  have expand : variance R ν = d * ∑ w, a (at4 w) := by
    have k (x : Edges G) : ψ x * ψ x =
        d * ∑ w, ψ x * entries (real R) (at4 w) x - ψ x * centre R ν := by
      rw [← Finset.mul_sum,Fintype.sum_prod_type,mul_left_comm]
      have e : d * ∑ p : (N ⊕ N) × (N ⊕ N), ∑ q : (N ⊕ N) × (N ⊕ N),
          entries (real R) (at4 (p,q)) x = R.trace (square x) := (square_entries R x).symm
      rw [e,← mul_sub]
      rfl
    have i (w) : Integrable (fun x => ψ x * entries (real R) (at4 w) x) (haar4 ν) :=
      ci (hψ.mul (entries_cont _ _))
    rw [← var]
    simp only [k]
    rw [integral_sub ((integrable_finsetSum _ fun w _ => i w).const_mul d) (ci (hψ.mul_const _)),
      integral_mul_const,mean,zero_mul,sub_zero,integral_const_mul,
      integral_finsetSum _ fun w _ => i w]
  have spread : d^2 * variance R ν ^ 2 ≤ ∑ J, a J ^ 2 := by
    have c1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun w => a (at4 w))
    have c2 : ∑ w, a (at4 w) ^ 2 ≤ ∑ J, a J ^ 2 := by
      rw [← Finset.sum_image (f := fun J => a J ^ 2) (fun _ _ _ _ h => inj h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun J => sq_nonneg _
    have n0 : (Fintype.card N : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have cd : ((Finset.univ : Finset (((N ⊕ N) × (N ⊕ N)) × ((N ⊕ N) × (N ⊕ N)))).card : ℝ) =
        (d⁻¹)^4 := by
      rw [Finset.card_univ]
      simp only [Fintype.card_prod,Fintype.card_sum,d,inv_inv]
      push_cast
      ring
    rw [cd] at c1
    have d0 : d ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero n0)
    calc d^2 * variance R ν ^ 2 = d^4 * (∑ w, a (at4 w))^2 := by rw [expand]; ring
      _ ≤ d^4 * ((d⁻¹)^4 * ∑ w, a (at4 w) ^ 2) :=
        mul_le_mul_of_nonneg_left c1 (by positivity)
      _ = ∑ w, a (at4 w) ^ 2 := by rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ d0,one_pow,one_mul]
      _ ≤ ∑ J, a J ^ 2 := c2
  let P (x y : Edges G) := ∏ i, R.trace (x i * (y i)⁻¹)
  have ls (i : Fin 4) : Squares fun x y : Edges G => R.trace (x i * (y i)⁻¹) :=
    R.squares (continuous_apply i)
  have ps (v : Fin 4 → Fin 4) :
      Squares fun x y : Edges G => ∏ i, R.trace (x (v i) * (y (v i))⁻¹) := by
    simp only [Fin.prod_univ_four]
    exact (((ls _).mul (ls _)).mul (ls _)).mul (ls _)
  have low : ∫ p : Edges G × Edges G, ψ p.1 * ψ p.2 * P p.1 p.2 ∂(haar4 ν).prod (haar4 ν) =
      d^4 * ∑ J, a J ^ 2 := by
    have e (p : Edges G × Edges G) : ψ p.1 * ψ p.2 * P p.1 p.2 =
        d^4 * ∑ J : Fin 4 → (N ⊕ N) × (N ⊕ N),
          (ψ p.1 * entries (real R) J p.1) * (ψ p.2 * entries (real R) J p.2) := by
      simp only [P,links_entries]
      rw [mul_left_comm,Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun J _ => by ring)
    simp only [e]
    have ec (J) := entries_cont (real R) J
    have ie (J) : Integrable (fun p : Edges G × Edges G => (ψ p.1 * entries (real R) J p.1) *
        (ψ p.2 * entries (real R) J p.2)) ((haar4 ν).prod (haar4 ν)) := kernel_int _
      (((hψ.mul (ec J)).comp continuous_fst).mul ((hψ.mul (ec J)).comp continuous_snd))
    rw [integral_const_mul,integral_finsetSum _ fun J _ => ie J]
    refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
    rw [integral_prod_mul (fun x => ψ x * entries (real R) J x)
      (fun x => ψ x * entries (real R) J x)]
    exact (sq _).symm
  have I := R.gram (E := Fin 4) (continuous_id : Continuous (id : Edges G → Edges G))
  have pc : Continuous fun p : Edges G × Edges G => P p.1 p.2 := (ps id).cont
  have mid := form_mono (haar4 ν) hψ pc ((I.power 4).cont) (by
    have e : (fun x y : Edges G => R.interaction (id x) (id y) ^ 4 - P x y) =
        fun x y => ∑ v ∈ Finset.univ.erase (id : Fin 4 → Fin 4),
          ∏ i, R.trace (x (v i) * (y (v i))⁻¹) := by
      funext x y
      rw [Colour.interaction,Fintype.sum_pow,← Finset.add_sum_erase _ _ (Finset.mem_univ id)]
      exact add_sub_cancel_left _ _
    rw [e]
    exact Squares.sum _ _ ps)
  have top := exp_term (haar4 ν) (I.scale hβ) hψ 4
  have q : ∫ p : Edges G × Edges G, ψ p.1 * ψ p.2 *
      ((β * R.interaction (id p.1) (id p.2))^4 / (Nat.factorial 4 : ℝ))
        ∂(haar4 ν).prod (haar4 ν) = β^4 / 24 * ∫ p : Edges G × Edges G,
          ψ p.1 * ψ p.2 * R.interaction (id p.1) (id p.2)^4 ∂(haar4 ν).prod (haar4 ν) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have f : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    simp only [f]
    ring
  have final : tube R ν β (centred R ν) (centred R ν) = exp (-(4*β)) *
      ∫ p : Edges G × Edges G, ψ p.1 * ψ p.2 * exp (β * R.interaction (id p.1) (id p.2))
        ∂(haar4 ν).prod (haar4 ν) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [ψ,Colour.kernel,id_eq,Fintype.card_fin]
    rw [mul_left_comm,← exp_add]
    congr 2
    push_cast
    ring
  rw [final]
  rw [low] at mid
  rw [q] at top
  have z : d^4 * (d^2 * variance R ν ^ 2) ≤ d^4 * ∑ J, a J ^ 2 :=
    mul_le_mul_of_nonneg_left spread (by positivity)
  calc exp (-(4*β)) * (β^4 / 24) * d^6 * variance R ν ^ 2
      = exp (-(4*β)) * (β^4 / 24 * (d^4 * (d^2 * variance R ν ^ 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (z.trans mid) (by positivity)).trans top) (exp_pos _).le

omit [T2Space G] [Nonempty N] in
theorem centred_left (β : ℝ) : tube R ν β (centred R ν) 1 = 0 := by
  have i : Integrable (fun g => R.trace g) ν :=
    R.cont_trace.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [tube_left,square_law]
  change (∫ g, (R.trace g - centre R ν) ∂ν) * _ = 0
  rw [integral_sub i (integrable_const _)]
  simp [centre]

end
end
end Theory.WilsonPair
