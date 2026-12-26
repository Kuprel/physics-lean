import math.WilsonResponse

/-!
# An upper bound for Wilson loops from moves of their time links

The setting is that of `math.WilsonResponse`. When the moves of every step j < T turn the r × T
loop by the same factor, its mean W obeys

  (C/N) l T² W² ≤ (∑ j, J j) (1 - W²),   l = N²/β,

where β C (J j) bounds the mean second derivative of the action for the step j (`response`).

If only the links of the loop itself move, J j is the number 2(d-1) of the plaquettes around a
link. This gives `single`: (C/N) l T W² ≤ 2(d-1) (1 - W²) in every dimension d ≥ 3.
-/

set_option autoImplicit false

namespace Theory.WilsonLoopBound
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCharge Theory.WilsonStrongCoupling
open Theory.WilsonTension Theory.WilsonGenerators Theory.WilsonScore Theory.WilsonResponse
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

/-! ## The loop turns -/

section
variable [Extra]
variable {G : Type} [Group G]

/-- The loop with r links in the direction 1 and T links in the time direction, read from the
end of its first side. -/
def ring (r T : ℕ) (x : Cell → G) : G :=
  path 1 (T • unit 0) r x * (path 0 (r • unit 1) T x)⁻¹ * (path 1 0 r x)⁻¹ * path 0 0 T x

theorem ring_trace {N : Type} [TopologicalSpace G] [Fintype N] [DecidableEq N] (R : Colour G N)
    (r T : ℕ) (x : Cell → G) : R.trace (ring r T x) = R.trace (loop 0 1 0 r T x) := by
  rw [ring,R.cyclic,loop,zero_add,zero_add]
  simp only [mul_assoc]

theorem ring_cont [TopologicalSpace G] [IsTopologicalGroup G] (r T : ℕ) :
    Continuous (ring (G := G) r T) :=
  (((path_cont _ _ _).mul (path_cont _ _ _).inv).mul (path_cont _ _ _).inv).mul (path_cont _ _ _)

/-- The frame at the first side of the loop is the rest of this side, its link moves with speed
one, and the link of the second side does not move. -/
structure Turns (r T j : ℕ) (V : (Cell → G) → (Axis → ℤ) → G) (a : (Axis → ℤ) → ℝ) : Prop where
  lt : j < T
  here : ∀ x, V x (j • unit 0) = (path 0 ((j+1) • unit 0) (T - (j+1)) x)⁻¹
  one : a (j • unit 0) = 1
  far : a (r • unit 1 + j • unit 0) = 0

variable {θ : ℝ → G} {V : (Cell → G) → (Axis → ℤ) → G} {a : (Axis → ℤ) → ℝ} {S : Finset Cell}
  {r T j : ℕ}

/-- **The loop is multiplied by the flow.** -/
theorem ring_nudge (s : Support j a S) (z : θ 0 = 1) (h : Turns r T j V a) (t : ℝ)
    (x : Cell → G) : ring r T (nudge θ V a S t x) = ring r T x * θ t := by
  have space (v : Axis → ℤ) : path 1 v r (nudge θ V a S t x) = path 1 v r x :=
    path_local fun k _ => nudge_off s t x fun e => absurd e axis10
  have side : path 0 (r • unit 1) T (nudge θ V a S t x) = path 0 (r • unit 1) T x := by
    refine path_local fun k _ => nudge_still s z t x fun e => ?_
    have u : (r • unit 1 : Axis → ℤ) 0 = 0 := by
      simp [unit,axis10.symm]
    rw [Pi.add_apply,u,zero_add,tick_self] at e
    have : k = j := by exact_mod_cast e
    rw [this]
    exact h.far
  have low : path 0 0 j (nudge θ V a S t x) = path 0 0 j x := by
    refine path_local fun k hk => nudge_off s t x fun _ => ?_
    dsimp only
    rw [zero_add,tick_self]
    omega
  have high : path 0 ((j+1) • unit 0) (T - (j+1)) (nudge θ V a S t x) =
      path 0 ((j+1) • unit 0) (T - (j+1)) x := by
    refine path_local fun k _ => nudge_off s t x fun _ => ?_
    dsimp only
    rw [Pi.add_apply,tick_self,tick_self]
    push_cast
    omega
  have cut (y : Cell → G) : path 0 0 T y =
      path 0 0 j y * y (j • unit 0,0) * path 0 ((j+1) • unit 0) (T - (j+1)) y := by
    have e : T = j + 1 + (T - (j+1)) := by have := h.lt; omega
    conv_lhs => rw [e]
    rw [path_add,path,zero_add,zero_add]
  have first : path 0 0 T (nudge θ V a S t x) = path 0 0 T x * θ t := by
    rw [cut,cut x,low,high,nudge_at s z t x (tick_self j),h.here,h.one,mul_one]
    group
  rw [ring,ring,space,space,side,first]
  group

end

/-! ## The bound -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  {R : Colour G N} {K : Type} [Fintype K] {C : ℝ} (g : Generators R K C)

omit [Extra] in
theorem inner_one (k : K) : ⟪g.X k,(1 : Matrix N N ℂ)⟫_ℝ = 0 := by
  have a : ((g.X k)ᴴ).trace.re = (g.X k).trace.re := by
    rw [Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re]
  have b : ((g.X k)ᴴ).trace.re = -(g.X k).trace.re := by
    rw [g.skew,Matrix.trace_neg,Complex.neg_re]
  rw [inner_def,Matrix.mul_one]
  linarith only [a,b]

omit [Extra] in
/-- Bessel's inequality for the distance of an element from a multiple of the identity. -/
theorem probe_sum (w : ℝ) (u : G) : ∑ k, ⟪g.X k,R.ρ u⟫_ℝ^2 ≤
    Fintype.card N * (1 + w^2) - 2 * w * (R.ρ u).trace.re := by
  have e (k : K) : ⟪g.X k,R.ρ u⟫_ℝ = ⟪g.X k,R.ρ u - w • (1 : Matrix N N ℂ)⟫_ℝ := by
    rw [inner_sub_right,inner_smul_right,inner_one,mul_zero,sub_zero]
  simp only [e]
  refine (g.bessel _).trans_eq ?_
  have o : ‖(1 : Matrix N N ℂ)‖^2 = Fintype.card N := by
    have := norm_sq R 1
    rwa [map_one] at this
  have i : ⟪R.ρ u,(1 : Matrix N N ℂ)⟫_ℝ = (R.ρ u).trace.re := by
    rw [real_inner_comm,inner_def,Matrix.conjTranspose_one,Matrix.one_mul]
  rw [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,o,norm_sq,inner_smul_right,i]
  ring

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- **An upper bound for the mean loop.** -/
theorem response (h : Limit R ν β P) (hb : 0 < β) (hC : 0 < C) {r T : ℕ}
    {V : ℕ → (Cell → G) → (Axis → ℤ) → G} {a : ℕ → (Axis → ℤ) → ℝ} {S : ℕ → Finset Cell}
    {B : ℕ → Finset ((Axis → ℤ) × Plane)} (F : ∀ j < T, Frames j (V j))
    (s : ∀ j < T, Support j (a j) (S j)) (hB : ∀ j < T, ∀ e ∈ S j, around unit e ⊆ B j)
    (st : ∀ j < T, ∀ p ∈ B j, Stands j p) (t : ∀ j < T, Turns r T j (V j) (a j)) {J : ℕ → ℝ}
    (J0 : ∀ j < T, 0 ≤ J j)
    (hJ : ∀ j < T, ∑ k, ∫ x, bend g β (V j) (a j) (B j) k x ∂P ≤ β * C * J j) :
    C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) * (T * mean R P r T)^2 ≤
      (∑ j ∈ Finset.range T, J j) * (1 - mean R P r T^2) := by
  have := h.prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have cR := R.cont
  have cr := ring_cont (G := G) r T
  set W := mean R P r T with hW
  have tr : ∫ x, (R.ρ (ring r T x)).trace.re ∂P = Fintype.card N * W := by
    have e (x : Cell → G) : (R.ρ (ring r T x)).trace.re =
        Fintype.card N * R.trace (loop 0 1 0 r T x) := by
      rw [← ring_trace,Colour.trace]
      field_simp
    simp only [e]
    rw [integral_const_mul]
    rfl
  -- the observables and their derivatives
  let f (k : K) (x : Cell → G) : ℝ := ⟪g.X k,R.ρ (ring r T x)⟫_ℝ
  let f' (k : K) (x : Cell → G) : ℝ :=
    (bracket 1 0 (g.X k) (g.X k)ᴴ * R.ρ (ring r T x)).trace.re
  have cf (k : K) : Continuous (f k) := by fun_prop
  have cf' (k : K) : Continuous (f' k) :=
    trace_cont (continuous_const.mul (cR.comp cr))
  have df (j : ℕ) (hj : j ∈ Finset.range T) (k : K) (x : Cell → G) :
      HasDerivAt (fun t => f k (nudge (g.flow k) (V j) (a j) (S j) t x)) (f' k x) 0 := by
    have hj := Finset.mem_range.mp hj
    have d := g.pair_deriv k 1 0 (g.X k)ᴴ (ring r T x)
    refine d.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp only [f,ring_nudge (s j hj) (g.zero k) (t j hj),neg_zero,mul_zero,g.zero,one_mul,mul_one]
    rfl
  have main := score_bound (P := P) (Finset.range T)
    (φ := fun j k => nudge (g.flow k) (V j) (a j) (S j))
    (f := fun j k => push g β (V j) (a j) (B j) k) (c := fun j k => bend g β (V j) (a j) (B j) k)
    (fun j hj k => nudge_score g h (F j (Finset.mem_range.mp hj)) (s j (Finset.mem_range.mp hj))
      (hB j (Finset.mem_range.mp hj)) (st j (Finset.mem_range.mp hj)) k)
    (fun j hj k => bend_cont g (F j (Finset.mem_range.mp hj)) k)
    (fun j hj k => push_deriv g (F j (Finset.mem_range.mp hj)) (s j (Finset.mem_range.mp hj))
      (st j (Finset.mem_range.mp hj)) k)
    (fun i hi j hj l k t x => push_later g (F i (Finset.mem_range.mp hi))
      (s j (Finset.mem_range.mp hj)) (st i (Finset.mem_range.mp hi)) l _ k t x)
    (g := f) (g' := f') cf cf' df
  have lhs : ∑ k, ∫ x, f' k x ∂P = C * (Fintype.card N * W) := by
    rw [← integral_finsetSum _ fun k _ => compact_int (cf' k),← tr,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [f']
    rw [← Complex.re_sum,← Matrix.trace_sum,← Finset.sum_mul]
    have e : ∑ k, bracket 1 0 (g.X k) (g.X k)ᴴ = C • (1 : Matrix N N ℂ) := by
      rw [← g.casimir_right]
      exact Finset.sum_congr rfl fun k _ => by rw [bracket,one_smul,zero_smul,sub_zero]
    rw [e,smul_mul_assoc,Matrix.one_mul,Matrix.trace_smul,Complex.real_smul,
      Complex.re_ofReal_mul]
  have var : ∑ k, ∫ x, f k x^2 ∂P ≤ Fintype.card N * (1 - W^2) := by
    rw [← integral_finsetSum _ fun k _ => compact_int (f := fun x => f k x^2) ((cf k).pow 2)]
    have c1 : Continuous fun x => (R.ρ (ring r T x)).trace.re := trace_cont (cR.comp cr)
    refine (integral_mono (compact_int (continuous_finsetSum _ fun k _ => (cf k).pow 2))
      (compact_int (f := fun x => Fintype.card N * (1 + W^2) - 2 * W * (R.ρ (ring r T x)).trace.re)
        (by fun_prop)) fun x => probe_sum g W (ring r T x)).trans_eq ?_
    rw [integral_sub (integrable_const _) ((compact_int c1).const_mul _),integral_const,
      probReal_univ,one_smul,integral_const_mul,tr]
    ring
  rw [Finset.card_range,lhs] at main
  have up : ∑ j ∈ Finset.range T, ∑ k, ∫ x, bend g β (V j) (a j) (B j) k x ∂P ≤
      β * C * ∑ j ∈ Finset.range T, J j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => hJ j (Finset.mem_range.mp hj)
  have sJ : 0 ≤ ∑ j ∈ Finset.range T, J j :=
    Finset.sum_nonneg fun j hj => J0 j (Finset.mem_range.mp hj)
  have k := main.trans (mul_le_mul up var (Finset.sum_nonneg fun k _ => integral_nonneg
    fun x => sq_nonneg _) (by positivity))
  refine le_of_mul_le_mul_left ?_ (show 0 < β * C * Fintype.card N by positivity)
  refine (le_of_eq ?_).trans (k.trans_eq ?_)
  · field_simp
  ring

omit [T2Space G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
/-- A bound for the second derivatives of each plaquette gives one for the step. -/
theorem bend_sum (h : Limit R ν β P) (hb : 0 < β) {j : ℕ} {V : (Cell → G) → (Axis → ℤ) → G}
    (F : Frames j V) {a : (Axis → ℤ) → ℝ} {B : Finset ((Axis → ℤ) × Plane)}
    {q : (Axis → ℤ) × Plane → (Cell → G) → ℝ} (cq : ∀ p, Continuous (q p))
    (hq : ∀ p ∈ B, ∀ x, -∑ k, (bracket (a p.1) (a (p.1 + unit p.2.val.2)) (g.X k)
      (bracket (a p.1) (a (p.1 + unit p.2.val.2)) (g.X k) (R.ρ (upper V p x))) *
        R.ρ (lower V p x)).trace.re ≤ C * Fintype.card N * q p x) :
    ∑ k, ∫ x, bend g β V a B k x ∂P ≤ β * C * ∑ p ∈ B, ∫ x, q p x ∂P := by
  have := h.prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← integral_finsetSum _ fun k _ => compact_int (bend_cont g F k),
    ← integral_finsetSum _ fun p _ => compact_int (cq p),← integral_const_mul]
  refine integral_mono (compact_int (continuous_finsetSum _ fun k _ => bend_cont g F k))
    (compact_int (continuous_const.mul (continuous_finsetSum _ fun p _ => cq p))) fun x => ?_
  simp only [bend]
  rw [← Finset.mul_sum,Finset.sum_comm,neg_mul,← mul_neg,← Finset.sum_neg_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => hq p hp x)
    (div_pos hb n0).le).trans_eq ?_
  rw [← Finset.mul_sum]
  field_simp

end

/-! ## Moves of the links of the loop only -/

section
variable [Extra]

/-- The plaquettes around a time link stand on time links of the same step. -/
theorem around_stands {j : ℕ} {y : Axis → ℤ} (hy : y 0 = j) {p : (Axis → ℤ) × Plane}
    (hp : p ∈ around unit (y,(0:Axis))) :
    Stands j p ∧ (p.1 = y ∨ p.1 + unit p.2.val.2 = y) := by
  have m := (mem_around unit (y,(0:Axis)) p).mp hp
  have lt := p.2.property
  simp only [Sides.links,grid,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at m
  rcases m with ⟨e,k⟩ | ⟨_,k⟩ | ⟨e,k⟩ | ⟨_,k⟩
  · exact ⟨⟨k.symm,by rw [← e,hy]⟩,Or.inl e.symm⟩
  · rw [← k] at lt
    exact absurd lt (Fin.not_lt_zero _)
  · refine ⟨⟨k.symm,?_⟩,Or.inr e.symm⟩
    have n : (0:Axis) ≠ p.2.val.2 := fun z => by
      rw [← z] at lt
      exact absurd lt (Fin.not_lt_zero _)
    have := congrFun e 0
    rw [Pi.add_apply,unit,Pi.single_eq_of_ne n,add_zero,hy] at this
    exact this.symm
  rw [← k] at lt
  exact absurd lt (Fin.not_lt_zero _)

/-- A time link lies in 2(d-1) plaquettes. -/
theorem around_time (y : Axis → ℤ) :
    (around unit (y,(0:Axis))).card ≤ 2 * (Extra.D + 2) := by
  let q (m : Fin (Extra.D + 2)) : Plane := ⟨(0,m.succ),Fin.succ_pos m⟩
  have sub : around unit (y,(0:Axis)) ⊆ Finset.univ.image (fun m => (y,q m)) ∪
      Finset.univ.image fun m => (y - unit m.succ,q m) := by
    intro p hp
    have m := (mem_around unit (y,(0:Axis)) p).mp hp
    obtain ⟨v,⟨⟨i,k⟩,lt⟩⟩ := p
    simp only [Sides.links,grid,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at m
    simp only at lt
    have i0 : i = 0 := by
      rcases m with ⟨_,z⟩ | ⟨_,z⟩ | ⟨_,z⟩ | ⟨_,z⟩
      · exact z.symm
      · rw [← z] at lt
        exact absurd lt (Fin.not_lt_zero _)
      · exact z.symm
      rw [← z] at lt
      exact absurd lt (Fin.not_lt_zero _)
    subst i0
    obtain ⟨n,rfl⟩ := Fin.exists_succ_eq.mpr lt.ne'
    rcases m with ⟨e,_⟩ | ⟨_,z⟩ | ⟨e,_⟩ | ⟨_,z⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n,Finset.mem_univ _,by rw [e]⟩)
    · exact absurd z (Fin.succ_ne_zero n).symm
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n,Finset.mem_univ _,by
        rw [e,add_sub_cancel_right]⟩)
    exact absurd z (Fin.succ_ne_zero n).symm
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  refine (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq ?_
  rw [Finset.card_univ,Fintype.card_fin]
  ring

variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N]
  [DecidableEq N] [Nonempty N] {R : Colour G N} {K : Type} [Fintype K] {C : ℝ}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The rest of the first side of the loop is a frame. -/
theorem rest_frames (T j : ℕ) :
    Frames j fun (x : Cell → G) _ => (path 0 ((j+1) • unit 0) (T - (j+1)) x)⁻¹ where
  cont _ := (path_cont _ _ _).inv
  later x x' h := by
    funext _
    refine congrArg _ (path_local fun k _ => h _ fun _ => ?_)
    dsimp only
    rw [Pi.add_apply,tick_self,tick_self]
    push_cast
    omega

/-- **Moves of single links**, in every dimension. -/
theorem single (g : Generators R K C) (hC : 0 < C) (h : Limit R ν β P) (hb : 0 < β) {r : ℕ}
    (hr : 1 ≤ r) (T : ℕ) :
    C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) * (T * mean R P r T)^2 ≤
      T * (2 * (Extra.D + 2)) * (1 - mean R P r T^2) := by
  classical
  have := h.prob
  let a (j : ℕ) (y : Axis → ℤ) : ℝ := if y = j • unit 0 then 1 else 0
  have k := response g h hb hC (r := r) (T := T)
    (V := fun j x _ => (path 0 ((j+1) • unit 0) (T - (j+1)) x)⁻¹) (a := a)
    (S := fun j => {(j • unit 0,(0:Axis))}) (B := fun j => around unit (j • unit 0,(0:Axis)))
    (J := fun _ => 2 * (Extra.D + 2)) (fun j _ => rest_frames T j) (fun j _ => ⟨fun e he => by
      rw [Finset.mem_singleton.mp he]
      exact ⟨rfl,tick_self j⟩,fun y _ ne => ite_eq_right fun e => ne (by rw [e]; simp)⟩)
    (fun j _ e he => by rw [Finset.mem_singleton.mp he])
    (fun j _ p hp => (around_stands (tick_self j) hp).1) (fun j hj => ⟨hj,fun _ => rfl,
      ite_eq_left rfl,ite_eq_right fun e => by
        have := congrFun e 1
        rw [Pi.add_apply,tick_ne j axis10,add_zero] at this
        simp [unit] at this
        omega⟩) (fun _ _ => by positivity) fun j _ => ?_
  · simpa using k
  refine (bend_sum g h hb (rest_frames T j) (q := fun _ _ => 1) (fun _ => continuous_const)
    fun p hp x => ?_).trans ?_
  · obtain ⟨st,e⟩ := around_stands (tick_self j) hp
    have ne : p.1 + unit p.2.val.2 ≠ p.1 := fun z => unit_ne _ (add_eq_left.mp z)
    have q : (a j p.1 = 0 ∨ a j (p.1 + unit p.2.val.2) = 0) ∧
        (a j p.1 - a j (p.1 + unit p.2.val.2))^2 = 1 := by
      rcases e with e | e
      · have u : a j p.1 = 1 := ite_eq_left e
        have v : a j (p.1 + unit p.2.val.2) = 0 := ite_eq_right fun z => ne (z.trans e.symm)
        rw [u,v]
        norm_num
      have u : a j p.1 = 0 := ite_eq_right fun z => ne (e.trans z.symm)
      have v : a j (p.1 + unit p.2.val.2) = 1 := ite_eq_left e
      rw [u,v]
      norm_num
    exact (g.bend_single q.1 _ _).trans_eq (by rw [q.2])
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have c := around_time (j • unit 0)
  have c' : ((around unit ((j • unit 0 : Axis → ℤ),(0:Axis))).card : ℝ) ≤ 2 * (Extra.D + 2) := by
    exact_mod_cast c
  simpa using c'

end
end
end Theory.WilsonLoopBound
