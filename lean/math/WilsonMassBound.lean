import math.WilsonGauge
import math.WilsonLimits
import math.WilsonPairVariance

/-!
# The lattice mass gap is finite at every positive coupling

Take any infinite-volume limit of the Wilson laws at any β > 0, for a colour
representation which is not trivial. Its transfer operator T does not vanish on the
orthogonal complement of the vacuum. So the lattice mass, minus the logarithm of the
norm of T there, is finite. The state which survives comes from a gauge invariant local
observable.

The bound is explicit. If ‖T ψ‖ ≤ q ‖ψ‖ for the states ψ of all gauge invariant local
observables of mean zero, then

  β⁴ exp(-140 β) / (49152 N¹⁰) ≤ q,

where N is the size of the matrices. The mass is therefore at most
140 β + 4 log(1/β) + log(49152 N¹⁰).

The bound is an upper bound on the mass. It does not show that the mass is positive.
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
  Theory.WilsonPair
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-! ## Observables on the two sides of a time step -/

section
variable [Extra]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- An observable which uses only links at or before time zero. -/
def Before (A : C(Cell → G,ℝ)) : Prop := ∃ s : Finset Cell,
  (∀ e ∈ s, if e.2 = 0 then e.1 0 ≤ -1 else e.1 0 ≤ 0) ∧ Uses s A

/-- An observable which uses only links at or after time one. -/
def After (B : C(Cell → G,ℝ)) : Prop := ∃ s : Finset Cell, (∀ e ∈ s, 1 ≤ e.1 0) ∧ Uses s B

/-- The mirror image of an observable of the past, as an observable of the half space. -/
def past (A : C(Cell → G,ℝ)) (h : Before A) : Half G :=
  ⟨⟨fun x => ((A (reflect x) : ℝ) : ℂ),by
      have := reflect_cont (G := G)
      fun_prop⟩,by
    classical
    obtain ⟨s,hs,u⟩ := h
    refine ⟨s.image flip,fun e he => ?_,fun x y q => ?_⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have k := hs i hi
      simp only [flip,Function.update_self]
      split_ifs at k ⊢ <;> omega
    · refine congrArg (fun t : ℝ => (t : ℂ)) (u _ _ fun e he => ?_)
      have w := q _ (Finset.mem_image_of_mem flip he)
      change (if e.2 = 0 then _ else _) = if e.2 = 0 then _ else _
      rw [w]⟩

/-- An observable of the future moved back by one time step. -/
def next (B : C(Cell → G,ℝ)) (h : After B) : Half G :=
  ⟨⟨fun x => ((B (shift (Pi.single 0 (-1)) x) : ℝ) : ℂ),by
      have := shift_cont (G := G) (Pi.single 0 (-1))
      fun_prop⟩,by
    classical
    obtain ⟨s,hs,u⟩ := h
    refine ⟨s.image fun e => (e.1 + Pi.single 0 (-1),e.2),fun e he => ?_,fun x y q => ?_⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have k := hs i hi
      simp only [Pi.add_apply,Pi.single_eq_same]
      omega
    · exact congrArg (fun t : ℝ => (t : ℂ))
        (u _ _ fun e he => q _ (Finset.mem_image_of_mem _ he))⟩

omit [IsTopologicalGroup G] in
theorem next_regauge {B : C(Cell → G,ℝ)} (h : After B) (i : GaugeInvariant B) (c : ℂ) :
    GaugeInvariant (next B h - c • one).1 := by
  intro k x
  change ((B (shift (Pi.single 0 (-1)) (regauge k x)) : ℝ) : ℂ) - c • (1 : ℂ) =
    ((B (shift (Pi.single 0 (-1)) x) : ℝ) : ℂ) - c • (1 : ℂ)
  rw [shift_regauge,i]

variable [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {P : Measure (Cell → G)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {vec : Half G →ₗ[ℂ] H} {T : H →L[ℂ] H}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem Realizes.bound (r : Realizes P vec T) (p : IsProbabilityMeasure P) (F : Half G) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ x, ‖F.1 x‖ ≤ a) : ‖vec F‖ ≤ a := by
  have e : ‖vec F‖^2 ≤ a^2 := by
    have k := norm_integral_le_of_norm_le_const (μ := P) (C := a^2)
      (f := fun x => conj (F.1 (reflect x)) * F.1 x) (Eventually.of_forall fun x => by
        rw [norm_mul,RCLike.norm_conj,sq]
        exact mul_le_mul (h _) (h _) (norm_nonneg _) ha)
    rw [probReal_univ,mul_one,← r.pairing,inner_self_eq_norm_sq_to_K] at k
    simpa using k
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ha two_ne_zero).mp e

omit [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem Realizes.pair_step (r : Realizes P vec T) {A B : C(Cell → G,ℝ)} (hA : Before A)
    (hB : After B) : ⟪vec (past A hA),T (vec (next B hB))⟫_ℂ = ((∫ x, A x * B x ∂P : ℝ) : ℂ) := by
  rw [r.step,r.pairing,← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change conj ((A (reflect (reflect x)) : ℝ) : ℂ) *
    ((B (shift (Pi.single 0 (-1)) (shift (Pi.single 0 1) x)) : ℝ) : ℂ) = _
  have z : shift (Pi.single 0 (-1)) (shift (Pi.single 0 1) x) = x := by
    funext e
    simp [shift,add_assoc,← Pi.single_add]
  rw [reflect_reflect,z,Complex.conj_ofReal,← Complex.ofReal_mul]

omit [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem Realizes.pair_past (r : Realizes P vec T) {A : C(Cell → G,ℝ)} (hA : Before A) :
    ⟪vec (past A hA),vec one⟫_ℂ = ((∫ x, A x ∂P : ℝ) : ℂ) := by
  rw [r.pairing,← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change conj ((A (reflect (reflect x)) : ℝ) : ℂ) * 1 = _
  rw [reflect_reflect,Complex.conj_ofReal,mul_one]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem Realizes.pair_next (r : Realizes P vec T) (hP : Reflective P) {B : C(Cell → G,ℝ)}
    (hB : After B) : ⟪vec one,vec (next B hB)⟫_ℂ = ((∫ x, B x ∂P : ℝ) : ℂ) := by
  rw [r.pairing,← integral_complex_ofReal]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    (mean_comp (hP.shifted (-1)) ⟨fun x => ((B x : ℝ) : ℂ),by fun_prop⟩)
  change conj (1:ℂ) * _ = _
  rw [map_one,one_mul]
  rfl

omit [Extra] [CompleteSpace H] in
/-- Removing the vacuum component does not increase the norm. -/
theorem remove_le {w : H} (hw : ‖w‖ = 1) (v : H) : ‖v - ⟪w,v⟫_ℂ • w‖ ≤ ‖v‖ := by
  let z := v - ⟪w,v⟫_ℂ • w
  have ww : ⟪w,w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hw]; norm_num
  have o : ⟪z,w⟫_ℂ = 0 := by
    have k : ⟪w,z⟫_ℂ = 0 := by
      simp only [z]
      rw [inner_sub_right,inner_smul_right,ww,mul_one,sub_self]
    rw [← inner_conj_symm,k,map_zero]
  have e : ‖z‖ * ‖z‖ ≤ ‖z‖ * ‖v‖ := by
    have a : ⟪z,z⟫_ℂ = ⟪z,v⟫_ℂ := by
      conv_lhs => rw [show z = v - ⟪w,v⟫_ℂ • w from rfl]
      rw [inner_sub_right,inner_smul_right,o,mul_zero,sub_zero]
    have b := norm_inner_le_norm (𝕜 := ℂ) z v
    rw [← a,inner_self_eq_norm_sq_to_K] at b
    simpa [sq] using b
  rcases (norm_nonneg z).eq_or_lt with k|k
  · change ‖z‖ ≤ ‖v‖
    rw [← k]
    exact norm_nonneg _
  exact le_of_mul_le_mul_left e k

omit [CompactSpace G] in
/-- A bound on T controls the correlation of the past with the future. The bound is used
only for the observable of the future, with a constant subtracted. -/
theorem Realizes.covariance (r : Realizes P vec T) (hP : Reflective P) {q : ℝ} (hq : 0 ≤ q)
    {A B : C(Cell → G,ℝ)} (hA : Before A) (hB : After B)
    (g : ∀ c : ℂ, ⟪vec one,vec (next B hB - c • one)⟫_ℂ = 0 →
      ‖T (vec (next B hB - c • one))‖ ≤ q * ‖vec (next B hB - c • one)‖)
    {a b : ℝ} (ha : ∀ x, |A x| ≤ a) (hb : ∀ x, |B x| ≤ b) :
    |∫ x, A x * B x ∂P - (∫ x, A x ∂P) * ∫ x, B x ∂P| ≤ q * (a * b) := by
  have a0 : 0 ≤ a := (abs_nonneg _).trans (ha 1)
  have b0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  let u := vec (past A hA)
  let v := vec (next B hB)
  let w := vec (one : Half G)
  have nu : ‖u‖ ≤ a := r.bound hP.prob _ a0 fun x => by
    change ‖((A (reflect x) : ℝ) : ℂ)‖ ≤ a
    rw [Complex.norm_real]
    exact ha _
  have nv : ‖v‖ ≤ b := r.bound hP.prob _ b0 fun x => by
    change ‖((B (shift _ x) : ℝ) : ℂ)‖ ≤ b
    rw [Complex.norm_real]
    exact hb _
  have ww : ⟪w,w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,r.unit]; norm_num
  have o : ⟪w,v - ⟪w,v⟫_ℂ • w⟫_ℂ = 0 := by
    rw [inner_sub_right,inner_smul_right,ww,mul_one,sub_self]
  have z : vec (next B hB - ⟪w,v⟫_ℂ • one) = v - ⟪w,v⟫_ℂ • w :=
    (map_sub vec _ _).trans (congrArg (v - ·) (map_smul vec _ _))
  have gz := g ⟪w,v⟫_ℂ (by rw [z]; exact o)
  rw [z] at gz
  have e : ((∫ x, A x * B x ∂P - (∫ x, A x ∂P) * ∫ x, B x ∂P : ℝ) : ℂ) =
      ⟪u,T (v - ⟪w,v⟫_ℂ • w)⟫_ℂ := by
    rw [map_sub,map_smul,r.fixed,inner_sub_right,inner_smul_right,r.pair_step,r.pair_past,
      r.pair_next hP]
    push_cast
    ring
  have k : |∫ x, A x * B x ∂P - (∫ x, A x ∂P) * ∫ x, B x ∂P| =
      ‖⟪u,T (v - ⟪w,v⟫_ℂ • w)⟫_ℂ‖ := by rw [← e,Complex.norm_real,Real.norm_eq_abs]
  rw [k]
  calc _ ≤ ‖u‖ * ‖T (v - ⟪w,v⟫_ℂ • w)‖ := norm_inner_le_norm _ _
    _ ≤ a * (q * b) := mul_le_mul nu (gz.trans
        (mul_le_mul_of_nonneg_left ((remove_le r.unit v).trans nv) hq)) (norm_nonneg _) a0
    _ = q * (a * b) := by ring

end

/-! ## The two squares -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype N] [DecidableEq N] (R : Colour G N) {β : ℝ}

theorem bottom_before : ∀ i, if (bottom i).2 = 0 then (bottom i).1 0 ≤ -1
    else (bottom i).1 0 ≤ 0 := by decide +kernel

theorem top_after : ∀ i, 1 ≤ (top i).1 0 := by decide +kernel

theorem below_card : below.card = 17 := by decide +kernel

theorem above_card : above.card = 17 := by decide +kernel

omit [IsTopologicalGroup G] in
theorem cost_local [Extra] {p : (Axis → ℤ) × Plane} {x y : Cell → G}
    (h : ∀ e ∈ (grid unit).links p, x e = y e) : cost R β p x = cost R β p y := by
  rw [cost,cost,Theory.WilsonInfinite.face_local (grid unit) p h]

theorem lower_before (f : C(G,ℝ)) : Before (lower R β f) := by
  classical
  refine ⟨below.biUnion (grid unit).links ∪ Finset.univ.image bottom,fun e he => ?_,
    fun x y h => ?_⟩
  · rcases Finset.mem_union.mp he with k|k
    · obtain ⟨p,hp,q⟩ := Finset.mem_biUnion.mp k
      exact below_past p hp e q
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp k
    exact bottom_before i
  have a : ∑ p ∈ below, cost R β p x = ∑ p ∈ below, cost R β p y :=
    Finset.sum_congr rfl fun p hp => cost_local R fun e he =>
      h e (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,hp,he⟩))
  have b : (fun i => x (bottom i)) = fun i => y (bottom i) := funext fun i =>
    h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  change Real.exp _ * f (square fun i => x (bottom i)) =
    Real.exp _ * f (square fun i => y (bottom i))
  rw [a,b]

theorem upper_after (f : C(G,ℝ)) : After (upper R β f) := by
  classical
  refine ⟨above.biUnion (grid unit).links ∪ Finset.univ.image top,fun e he => ?_,
    fun x y h => ?_⟩
  · rcases Finset.mem_union.mp he with k|k
    · obtain ⟨p,hp,q⟩ := Finset.mem_biUnion.mp k
      exact above_future p hp e q
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp k
    exact top_after i
  have a : ∑ p ∈ above, cost R β p x = ∑ p ∈ above, cost R β p y :=
    Finset.sum_congr rfl fun p hp => cost_local R fun e he =>
      h e (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,hp,he⟩))
  have b : (fun i => x (top i)) = fun i => y (top i) := funext fun i =>
    h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  change Real.exp _ * f (square fun i => x (top i)) =
    Real.exp _ * f (square fun i => y (top i))
  rw [a,b]

variable [Nonempty N]

omit [IsTopologicalGroup G] in
theorem costs (hβ : 0 ≤ β) {s : Finset ((Axis → ℤ) × Plane)} (hs : s.card = 17) (x : Cell → G) :
    0 ≤ ∑ p ∈ s, cost R β p x ∧ ∑ p ∈ s, cost R β p x ≤ 34 * β := by
  have r (p) : 0 ≤ cost R β p x ∧ cost R β p x ≤ 2 * β := by
    obtain ⟨l,u⟩ := abs_le.mp (R.bound ((grid unit).face p x))
    exact ⟨mul_nonneg hβ (sub_nonneg.mpr u),by
      have := mul_le_mul_of_nonneg_left (show 1 - R.trace ((grid unit).face p x) ≤ 2 by
        linarith only [l]) hβ
      unfold cost
      linarith only [this]⟩
  refine ⟨Finset.sum_nonneg fun p _ => (r p).1,?_⟩
  have b := Finset.sum_le_card_nsmul s (fun p => cost R β p x) (2 * β) fun p _ => (r p).2
  rw [hs,nsmul_eq_mul] at b
  push_cast at b
  linarith only [b]

theorem weight_abs {t : ℝ} (ht : t ≤ 34 * β) {f a : ℝ} (hf : |f| ≤ a) :
    |Real.exp t * f| ≤ Real.exp (34 * β) * a := by
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr ht) hf (abs_nonneg _) (Real.exp_pos _).le

omit [IsTopologicalGroup G] in
theorem centred_abs [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    [SecondCountableTopology G] (ν : Measure G) [IsProbabilityMeasure ν] (g : G) :
    |centred R ν g| ≤ 2 := by
  have a : |centre R ν| ≤ 1 := by
    have k := norm_integral_le_of_norm_le_const (μ := ν) (C := 1) (f := fun g => R.trace g)
      (Eventually.of_forall fun g => R.bound g)
    rwa [probReal_univ,mul_one,Real.norm_eq_abs] at k
  have b := abs_sub (R.trace g) (centre R ν)
  change |R.trace g - centre R ν| ≤ 2
  linarith only [a,b,R.bound g]

end

/-! ## The bound on the transfer operator -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- The exact torus identity in the limit. The unknown constant is removed by comparing
with the constant function. -/
theorem Limit.tube (h : Limit R ν β P) (f g : C(G,ℝ)) (hg : ∀ u a, g (u * a * u⁻¹) = g a) :
    (∫ x, lower R β f x * upper R β g x ∂P) * WilsonPair.tube R ν β 1 1 =
      WilsonPair.tube R ν β f g * ∫ x, lower R β 1 x * upper R β 1 x ∂P := by
  obtain ⟨l,_,hl,t⟩ := h.tends
  refine tendsto_nhds_unique_of_eventuallyEq ((t (lower R β f * upper R β g)).mul_const _)
    ((t (lower R β 1 * upper R β 1)).const_mul _) ?_
  filter_upwards [(eventually_ge_atTop 2).filter_mono hl] with n hn
  rw [torus_integral,torus_integral]
  have a := torus_tube (L := 2*n+1+1) R β ν (by omega) f g hg
  have b := torus_tube (L := 2*n+1+1) R β ν (by omega) 1 1 (fun _ _ => rfl)
  simp only [ContinuousMap.mul_apply]
  rw [a,b]
  ring

variable [Nonempty N] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {vec : Half G →ₗ[ℂ] H} {T : H →L[ℂ] H}

omit [T2Space G] in
theorem tube_one_le (hβ : 0 ≤ β) : WilsonPair.tube R ν β 1 1 ≤ 1 := by
  rw [tube_one]
  have k := norm_integral_le_of_norm_le_const (μ := haar4 ν) (C := 1)
    (f := fun y => R.kernel β 1 y) (Eventually.of_forall fun y => by
      have b := R.bounds hβ (1 : Edges G) y
      rw [Real.norm_eq_abs,abs_of_nonneg ((Real.exp_pos _).le.trans b.1)]
      exact b.2)
  rw [probReal_univ,mul_one] at k
  exact (le_abs_self _).trans k

/-- The bound with the Haar variance of the normalized character. -/
theorem Realizes.floor_variance (r : Realizes P vec T) (h : Limit R ν β P) (hβ : 0 ≤ β) {q : ℝ}
    (hq : 0 ≤ q) (g : ∀ F : Half G, GaugeInvariant F.1 → ⟪vec one,vec F⟫_ℂ = 0 →
      ‖T (vec F)‖ ≤ q * ‖vec F‖) :
    β^4 * Real.exp (-(140*β)) * variance R ν ^ 2 / (192 * (2 * (Fintype.card N : ℝ))^6) ≤ q := by
  have hP := h.reflective
  have pr := h.prob
  let t := min q 1
  have t0 : 0 ≤ t := le_min hq zero_le_one
  have t1 : t ≤ 1 := min_le_right _ _
  have gt : ∀ F : Half G, GaugeInvariant F.1 → ⟪vec one,vec F⟫_ℂ = 0 →
      ‖T (vec F)‖ ≤ t * ‖vec F‖ := fun F i o => by
    rcases min_choice q 1 with e|e
    · simpa only [t,e] using g F i o
    · simp only [t,e]
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right r.norm (norm_nonneg _))
  let s := Real.exp (34*β)
  have s1 : 1 ≤ s := Real.one_le_exp (by positivity)
  let c := centred R ν
  have cinv : ∀ u a, c (u * a * u⁻¹) = c a := fun u a => by
    change R.trace _ - _ = R.trace _ - _
    rw [R.invariant]
  have gu (f : C(G,ℝ)) (hf : ∀ u a, f (u * a * u⁻¹) = f a) (z : ℂ) :=
    gt _ (next_regauge (upper_after (β := β) R f) (upper_regauge R β f hf) z)
  have la (f : C(G,ℝ)) {a : ℝ} (hf : ∀ g, |f g| ≤ a) (x) : |lower R β f x| ≤ s * a :=
    weight_abs (costs R hβ below_card x).2 (hf _)
  have ua (f : C(G,ℝ)) {a : ℝ} (hf : ∀ g, |f g| ≤ a) (x) : |upper R β f x| ≤ s * a :=
    weight_abs (costs R hβ above_card x).2 (hf _)
  have one1 : ∀ g : G, |(1 : C(G,ℝ)) g| ≤ 1 := fun g => by simp
  have c2 : ∀ g : G, |c g| ≤ 2 := centred_abs R ν
  have l1 (x) : 1 ≤ lower R β 1 x := by
    change 1 ≤ Real.exp _ * 1
    rw [mul_one]
    exact Real.one_le_exp (costs R hβ below_card x).1
  have u1 (x) : 1 ≤ upper R β 1 x := by
    change 1 ≤ Real.exp _ * 1
    rw [mul_one]
    exact Real.one_le_exp (costs R hβ above_card x).1
  have mean1 {f : C(Cell → G,ℝ)} (hf : ∀ x, 1 ≤ f x) : 1 ≤ ∫ x, f x ∂P := by
    have k := integral_mono (μ := P) (integrable_const (1:ℝ)) (cont_int f.continuous) hf
    simpa using k
  have both : 1 ≤ ∫ x, lower R β 1 x * upper R β 1 x ∂P :=
    mean1 (f := lower R β 1 * upper R β 1) fun x => one_le_mul_of_one_le_of_one_le (l1 x) (u1 x)
  have k0 : 0 < WilsonPair.tube R ν β 1 1 := by
    rw [tube_one]
    exact kernel_pos R β (haar4 ν) 1
  have k1 : WilsonPair.tube R ν β 1 1 ≤ 1 := tube_one_le hβ
  -- the mean of the lower square alone is small
  have small_low : |∫ x, lower R β c x ∂P| ≤ t * (2 * s^2) := by
    have z : ∫ x, lower R β c x * upper R β 1 x ∂P = 0 := by
      have e := h.tube c 1 (fun _ _ => rfl)
      rw [centred_left,zero_mul] at e
      exact (mul_eq_zero.mp e).resolve_right k0.ne'
    have b := r.covariance hP t0 (lower_before R c) (upper_after R 1) (gu 1 fun _ _ => rfl)
      (la c c2) (ua 1 one1)
    rw [z,zero_sub,abs_neg,abs_mul] at b
    have m := mean1 u1
    calc |∫ x, lower R β c x ∂P| ≤ |∫ x, lower R β c x ∂P| * |∫ x, upper R β 1 x ∂P| :=
        le_mul_of_one_le_right (abs_nonneg _) (m.trans (le_abs_self _))
      _ ≤ _ := b
      _ = t * (2 * s^2) := by ring
  have small_up : |∫ x, upper R β c x ∂P| ≤ t * (2 * s^2) := by
    have z : ∫ x, lower R β 1 x * upper R β c x ∂P = 0 := by
      have e := h.tube 1 c cinv
      rw [tube_symm R ν β 1 c,centred_left,zero_mul] at e
      exact (mul_eq_zero.mp e).resolve_right k0.ne'
    have b := r.covariance hP t0 (lower_before R 1) (upper_after R c) (gu c cinv)
      (la 1 one1) (ua c c2)
    rw [z,zero_sub,abs_neg,abs_mul] at b
    have m := mean1 l1
    calc |∫ x, upper R β c x ∂P| ≤ |∫ x, lower R β 1 x ∂P| * |∫ x, upper R β c x ∂P| :=
        le_mul_of_one_le_left (abs_nonneg _) (m.trans (le_abs_self _))
      _ ≤ _ := b
      _ = t * (2 * s^2) := by ring
  have n0 : 0 ≤ WilsonPair.tube R ν β c c := le_trans (by positivity) (tube_floor R ν hβ)
  have main : WilsonPair.tube R ν β c c ≤ ∫ x, lower R β c x * upper R β c x ∂P := by
    have e := h.tube c c cinv
    have w : 0 ≤ ∫ x, lower R β c x * upper R β c x ∂P := by
      refine nonneg_of_mul_nonneg_left ?_ k0
      rw [e]
      exact mul_nonneg n0 (zero_le_one.trans both)
    calc WilsonPair.tube R ν β c c ≤
        WilsonPair.tube R ν β c c * ∫ x, lower R β 1 x * upper R β 1 x ∂P :=
          le_mul_of_one_le_right n0 both
      _ = (∫ x, lower R β c x * upper R β c x ∂P) * WilsonPair.tube R ν β 1 1 := e.symm
      _ ≤ _ := mul_le_of_le_one_right w k1
  have b := r.covariance hP t0 (lower_before R c) (upper_after R c) (gu c cinv) (la c c2) (ua c c2)
  have pq : |(∫ x, lower R β c x ∂P) * ∫ x, upper R β c x ∂P| ≤ t * (4 * s^4) := by
    rw [abs_mul]
    calc _ ≤ (t * (2 * s^2)) * (t * (2 * s^2)) :=
        mul_le_mul small_low small_up (abs_nonneg _) (by positivity)
      _ = t * (t * (4 * s^4)) := by ring
      _ ≤ t * (1 * (4 * s^4)) := by gcongr
      _ = t * (4 * s^4) := by ring
  have s24 : s^2 ≤ s^4 := pow_le_pow_right₀ s1 (by norm_num)
  have total : WilsonPair.tube R ν β c c ≤ q * (8 * s^4) := by
    have b' := (abs_le.mp b).2
    have p' := (abs_le.mp pq).2
    have x : t * (s * 2 * (s * 2)) ≤ t * (4 * s^4) := by
      refine mul_le_mul_of_nonneg_left ?_ t0
      linarith only [s24]
    have y : t * (8 * s^4) ≤ q * (8 * s^4) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    linarith only [main,b',p',x,y]
  have fl := (tube_floor R ν hβ).trans total
  have es : s^4 = Real.exp (136*β) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ee : Real.exp (-(140*β)) * Real.exp (136*β) = Real.exp (-(4*β)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have d0 : (0:ℝ) < 2 * (Fintype.card N : ℝ) := by
    have : 0 < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity
  have e0 := Real.exp_pos (136*β)
  rw [div_le_iff₀ (by positivity)]
  rw [es,← ee,inv_pow] at fl
  have z := mul_le_mul_of_nonneg_right fl
    (show 0 ≤ 24 * (2 * (Fintype.card N : ℝ))^6 / Real.exp (136*β) by positivity)
  have lhs : Real.exp (-(140*β)) * Real.exp (136*β) * (β^4 / 24) *
      ((2 * (Fintype.card N : ℝ))^6)⁻¹ * variance R ν ^ 2 *
        (24 * (2 * (Fintype.card N : ℝ))^6 / Real.exp (136*β)) =
      β^4 * Real.exp (-(140*β)) * variance R ν ^ 2 := by
    field_simp
  have rhs : q * (8 * Real.exp (136*β)) * (24 * (2 * (Fintype.card N : ℝ))^6 /
      Real.exp (136*β)) = q * (192 * (2 * (Fintype.card N : ℝ))^6) := by
    field_simp
    ring
  rwa [lhs,rhs] at z

/-- **A lower bound for the transfer operator away from the vacuum, at every β ≥ 0.** Here
N is the size of the matrices, and the representation is not trivial. The number q needs to
bound T only on gauge invariant local observables of mean zero. -/
theorem Realizes.floor (r : Realizes P vec T) (h : Limit R ν β P) (hβ : 0 ≤ β)
    (hr : ∃ g, R.ρ g ≠ 1) {q : ℝ} (hq : 0 ≤ q)
    (g : ∀ F : Half G, GaugeInvariant F.1 → ⟪vec one,vec F⟫_ℂ = 0 →
      ‖T (vec F)‖ ≤ q * ‖vec F‖) :
    β^4 * Real.exp (-(140*β)) / (49152 * (Fintype.card N : ℝ)^10) ≤ q := by
  refine le_trans ?_ (r.floor_variance h hβ hq g)
  have n0 : 0 < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
  have v := pow_le_pow_left₀ (by positivity) (variance_ge R ν hr) 2
  have e : β^4 * Real.exp (-(140*β)) / (49152 * (Fintype.card N : ℝ)^10) =
      β^4 * Real.exp (-(140*β)) * (1 / (2 * (Fintype.card N : ℝ)^2))^2 /
        (192 * (2 * (Fintype.card N : ℝ))^6) := by
    field_simp
    ring
  rw [e]
  gcongr

/-- **The mass gap is finite.** At every β > 0, and for every infinite-volume limit, there is
a gauge invariant local observable of mean zero whose state survives a time step. -/
theorem Realizes.finite_gap (r : Realizes P vec T) (h : Limit R ν β P) (hβ : 0 < β)
    (hr : ∃ g, R.ρ g ≠ 1) :
    ∃ F : Half G, GaugeInvariant F.1 ∧ ⟪vec one,vec F⟫_ℂ = 0 ∧ T (vec F) ≠ 0 := by
  by_contra! z
  have f := r.floor h hβ.le hr le_rfl fun F i o => by rw [z F i o]; simp
  have n0 : 0 < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
  have p : 0 < β^4 * Real.exp (-(140*β)) / (49152 * (Fintype.card N : ℝ)^10) := by positivity
  exact absurd f p.not_ge

/-- **An explicit upper bound for the lattice mass at every β > 0.** It holds already for the
mass measured on gauge invariant local observables. -/
theorem Realizes.mass_le (r : Realizes P vec T) (h : Limit R ν β P) (hβ : 0 < β)
    (hr : ∃ g, R.ρ g ≠ 1) {m : ℝ}
    (g : ∀ F : Half G, GaugeInvariant F.1 → ⟪vec one,vec F⟫_ℂ = 0 →
      ‖T (vec F)‖ ≤ Real.exp (-m) * ‖vec F‖) :
    m ≤ 140 * β + 4 * Real.log (1/β) + Real.log (49152 * (Fintype.card N : ℝ)^10) := by
  have f := r.floor h hβ.le hr (Real.exp_pos _).le g
  have n0 : 0 < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
  have p : 0 < β^4 * Real.exp (-(140*β)) / (49152 * (Fintype.card N : ℝ)^10) := by positivity
  have k := Real.log_le_log p f
  rw [Real.log_exp,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,Real.log_pow] at k
  rw [one_div,Real.log_inv]
  push_cast at k
  linarith only [k]

end
end
end Theory.WilsonVacuum
