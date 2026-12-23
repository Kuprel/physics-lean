import math.WilsonClamp

/-!
# States of the slices 0 and 1

Let ψ = g(z) M, where g is a continuous function of the matrices of finitely many spatial links at
the times 0 and 1, and M is a constant vector. Suppose that ⟪M,Λⁿ(z) M⟫ is a pairing of the
later slices with their mirror image, and that this pairing decays like cⁿ in the mean (`Split`).
Then ψ grows at most like cⁿ under the transport (`Limit.seed`). For polynomials g with the weight
of the plaquettes this is `Limit.clamp`, and the general case follows since `Slow` is closed under
sums and limits.
-/

set_option autoImplicit false

namespace Theory.WilsonRail
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open scoped InnerProductSpace
noncomputable section

section
variable [Extra] {G E : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The vector function g(z) M. -/
def times (M : E) : C(Cell → G,ℝ) →ₗ[ℝ] C(Cell → G,E) where
  toFun g := ⟨fun z => g z • M,g.continuous.smul continuous_const⟩
  map_add' _ _ := ContinuousMap.ext fun _ => add_smul _ _ _
  map_smul' c _ := ContinuousMap.ext fun _ => mul_smul c _ _

omit [Group G] in
theorem times_apply (M : E) (g : C(Cell → G,ℝ)) (z : Cell → G) : times M g z = g z • M := rfl

omit [Group G] in
theorem times_cont [CompactSpace G] (M : E) :
    Continuous fun g : C(Cell → G,ℝ) => times M g :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : C(Cell → G,ℝ) × (Cell → G) => p.1 p.2 • M
    fun_prop)

omit [Group G] [TopologicalSpace G] in
theorem Ahead.climb {Λ : (Cell → G) → E →L[ℝ] E} (h : Ahead Λ) (r n : ℕ) :
    Ahead (climb Λ r n) := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨a,ha,v⟩ := h
    obtain ⟨s,hs,u⟩ := ih
    refine ⟨a ∪ s.image (moved (ahead r)),fun e he => ?_,fun x y k => ?_⟩
    · rcases Finset.mem_union.mp he with he | he
      · exact ha e he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have := hs i hi
      change 0 ≤ (i.1 + ahead r) 1
      rw [Pi.add_apply,ahead_side]
      omega
    change (Λ x).comp _ = (Λ y).comp _
    rw [v x y fun e he => k e (Finset.mem_union_left _ he),
      u (shift (ahead r) x) (shift (ahead r) y) fun e he =>
        k _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))]

omit [Group G] in
/-- After enough steps every function of finitely many links lies in the half space. -/
theorem Ahead.enter {Λ : C(Cell → G,E →L[ℝ] E)} (h : Ahead Λ) {r : ℕ} (hr : 1 ≤ r)
    {S : Finset Cell} {ψ : C(Cell → G,E)} (u : Sees S ψ) {n : ℕ} (hn : S.sup size ≤ n) :
    ((trans Λ r)^n) ψ ∈ Half E := by
  classical
  obtain ⟨a,ha,v⟩ := h.climb r n
  refine ⟨a ∪ S.image (moved (ahead (n*r))),fun e he => ?_,fun x y k => ?_⟩
  · rcases Finset.mem_union.mp he with he | he
    · exact ha e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have a := coord_le i 1
    have b := (Finset.le_sup (f := size) hi).trans hn
    have c : n ≤ n*r := Nat.le_mul_of_pos_right n hr
    change 0 ≤ (i.1 + ahead (n*r)) 1
    rw [Pi.add_apply,ahead_side]
    omega
  rw [trans_pow,trans_pow,v x y fun e he => k e (Finset.mem_union_left _ he),
    u (shift _ x) (shift _ y) fun e he =>
      k _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))]

variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The diagonal coefficient at M of a transport by 2n steps is a pairing of two functions of the
later slices, whose reflected norms have a product of order c⁴ⁿ. -/
def Split (P : Measure (Cell → G)) (Λ : (Cell → G) → E →L[ℝ] E) (r : ℕ) (c : ℝ) (M : E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∃ s t : C(Cell → G,ℂ), Late s ∧ Late t ∧
    (∀ z, ⟪M,climb Λ r (2*n) z M⟫_ℝ = ⟪s (fold z),t z⟫_ℝ) ∧
      (∫ z, ⟪s (fold z),s z⟫_ℝ ∂P.map axial) * (∫ z, ⟪t (fold z),t z⟫_ℝ ∂P.map axial) ≤
        (K * c^(2*n))^2

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

theorem agree_union [DecidableEq Cell] {E F : Finset Cell} (d : Disjoint E F) (x y : Cell → G) :
    agree R E x y + agree R F x y = 1 + agree R (E ∪ F) x y := by
  unfold agree
  rw [Finset.sum_union d]
  ring

theorem agree_thru [IsTopologicalGroup G] [DecidableEq Cell] (E : Finset Cell) :
    Thru R (E ∪ E.image opp) fun z => agree R E z (fold z) := by
  refine ⟨agree_cont R E,fun x y h => ?_⟩
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun e he => ?_)
  rw [trace_parts,trace_parts,h e (Finset.mem_union_left _ he)]
  have a : R.ρ (fold x e) = R.ρ (fold y e) :=
    h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
  rw [a]

theorem adjoin_sees {S : Finset Cell} {p : C(Cell → G,ℝ)}
    (hp : p ∈ Algebra.adjoin ℝ (letters R S)) : Sees S p := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨e,he,k,rfl⟩ := hp
    exact fun x y h => congrArg (tone R k) (h e he)
  | algebraMap r => exact fun _ _ _ => rfl
  | add p q _ _ a b => exact fun x y h => congrArg₂ (· + ·) (a x y h) (b x y h)
  | mul p q _ _ a b => exact fun x y h => congrArg₂ (· * ·) (a x y h) (b x y h)

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r : ℕ} {Λ : C(Cell → G,E →L[ℝ] E)} {c : ℝ} {M : E}

omit [Nonempty N] in
/-- The norm after n steps of the transport. -/
theorem _root_.Theory.WilsonVacuum.Limit.pr_times [IsProbabilityMeasure P] (h : Limit R ν β P)
    (a : Ahead Λ) (f : Faces r Λ Λ) (M : E) (g : C(Cell → G,ℝ)) (n : ℕ) :
    pr P E (((trans Λ r)^n) (times M g)) (((trans Λ r)^n) (times M g)) =
      ∫ z, g (reflectAlong 1 z) * g (shift (ahead (2*n*r)) z) * ⟪M,climb Λ r (2*n) z M⟫_ℝ
        ∂P.map axial := by
  rw [(h.frame a f).double,pr_apply]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [trans_pow,times_apply,times_apply,map_smul,real_inner_smul_left,real_inner_smul_right]
  exact (mul_assoc _ _ _).symm

/-- **It is enough to consider products of letters, with any weight which has no zeros.** -/
theorem _root_.Theory.WilsonVacuum.Limit.dense_slow [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) {T : Finset Cell} {w : C(Cell → G,ℝ)}
    (hw : Thru R T w) (nz : ∀ z, w z ≠ 0)
    (H : ∀ p ∈ Submonoid.closure (letters R T),
      Slow (pr P E) (Half E) (trans Λ r) c (times M (w * p))) {g : C(Cell → G,ℝ)}
    (hg : Thru R T g) : Slow (pr P E) (Half E) (trans Λ r) c (times M g) := by
  have F := h.frame a f
  have poly {p : C(Cell → G,ℝ)} (hp : p ∈ Algebra.adjoin ℝ (letters R T)) :
      Slow (pr P E) (Half E) (trans Λ r) c (times M (w * p)) := by
    rw [← Subalgebra.mem_toSubmodule,Algebra.adjoin_eq_span] at hp
    induction hp using Submodule.span_induction with
    | mem p hp => exact H p hp
    | zero =>
      rw [mul_zero,map_zero]
      exact Slow.zero
    | add p q _ _ a b =>
      rw [mul_add,map_add]
      exact a.add F b
    | smul t p _ q =>
      rw [mul_smul_comm,map_smul]
      exact q.smul t
  let k : C(Cell → G,ℝ) := ⟨fun z => (w z)⁻¹ * g z,(w.continuous.inv₀ nz).mul g.continuous⟩
  have tk : Thru R T k := ⟨k.continuous,fun x y q => by
    change (w x)⁻¹ * g x = (w y)⁻¹ * g y
    rw [hw.fiber x y q,hg.fiber x y q]⟩
  have e : w * k = g := ContinuousMap.ext fun z => mul_inv_cancel_left₀ (nz z) _
  have := mem_closure_iff_nhdsWithin_neBot.mp (tk.mem : k ∈ closure (_ : Set C(Cell → G,ℝ)))
  have cw : Continuous fun p : C(Cell → G,ℝ) => times M (w * p) :=
    (times_cont M).comp (continuous_const.mul continuous_id)
  have seen {p : C(Cell → G,ℝ)} (hp : Sees T p) : Sees T (times M (w * p)) := fun x y q => by
    change (w x * p x) • M = (w y * p y) • M
    rw [hp x y q,hw.sees x y q]
  rw [← e]
  refine Slow.limit F (l := 𝓝[Algebra.adjoin ℝ (letters R T)] k)
    (f := fun p => times M (w * p)) (I := T.sup size) (a.enter hr (seen tk.sees) le_rfl) ?_
      fun n => ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact ⟨a.enter hr (seen (adjoin_sees R hp)) le_rfl,poly hp⟩
  exact (((slow_cont n).comp cw).tendsto k).mono_left nhdsWithin_le_nhds

/-- Two dominated functions with the weight of the plaquettes. -/
theorem _root_.Theory.WilsonVacuum.Limit.seed_word [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 < β) (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) (sp : Split P Λ r c M)
    {E₀ : Finset Cell} (hE : ∀ e ∈ E₀, e.1 0 = 1 ∧ e.2 ≠ 0) {k l : ℕ} {v w : (Cell → G) → ℝ}
    (dv : Dom R E₀ k v) (dw : Dom R E₀ l w) {g : C(Cell → G,ℝ)}
    (hg : ∀ z, g z = Real.exp (-β * agree R E₀ z (fold z)) * (v (fold z) * w z)) :
    Slow (pr P E) (Half E) (trans Λ r) c (times M g) := by
  classical
  let S := E₀ ∪ E₀.image opp
  have u : Sees S (times M g) := fun x y q => by
    have x' : ∀ e ∈ E₀, x e = y e := fun e he => q e (Finset.mem_union_left _ he)
    have y' : ∀ e ∈ E₀, fold x e = fold y e := fun e he =>
      q _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
    rw [times_apply,times_apply,hg,hg,agree_reads R E₀ x y (fold x) (fold y) x' y',dw.sees x y x',
      dv.sees _ _ y']
  obtain ⟨K,hK,ev⟩ := sp
  let C : ℝ := (Nat.factorial (k+k) : ℝ) / β^(k+k) * ((Nat.factorial (l+l) : ℝ) / β^(l+l))
  have hC : 0 ≤ C := by positivity
  refine ⟨⟨_,a.enter hr u le_rfl⟩,√C * K,?_⟩
  filter_upwards [ev,eventually_gt_atTop (E₀.sup size)] with n hn hm
  obtain ⟨s,t,ls,lt,e,b⟩ := hn
  let σ : Axis → ℤ := ahead (2*n*r)
  have σ0 : σ 0 = 0 := ahead_time _
  have σ1 : σ 1 = ((2*n*r : ℕ) : ℤ) := ahead_side _
  let E₁ := E₀.image facing
  let E₂ := E₀.image (moved σ)
  have dis : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i,hi,q⟩ := Finset.mem_image.mp h2
    have q1 : (i.1 + σ) 1 = (facing e).1 1 := congrArg (fun e : Cell => e.1 1) q
    rw [Pi.add_apply,σ1,facing_side] at q1
    have a1 := coord_le e 1
    have b1 := Finset.le_sup (f := size) he
    have a2 := coord_le i 1
    have b2 := Finset.le_sup (f := size) hi
    have c1 : 2*n ≤ 2*n*r := Nat.le_mul_of_pos_right _ hr
    split_ifs at q1 <;> omega
  have hE' : ∀ e ∈ E₁ ∪ E₂, e.1 0 = 1 ∧ e.2 ≠ 0 := fun e he => by
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      exact ⟨(facing_time i).trans (hE i hi).1,(hE i hi).2⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    refine ⟨?_,(hE i hi).2⟩
    change (i.1 + σ) 0 = 1
    rw [Pi.add_apply,σ0,add_zero]
    exact (hE i hi).1
  have two {j : ℕ} {v : (Cell → G) → ℝ} (d : Dom R E₀ j v) :
      Dom R (E₁ ∪ E₂) (j+j) fun z => v (reflectAlong 1 z) * v (shift σ z) :=
    (d.mirror.mono Finset.subset_union_left).mul ((d.shift σ).mono Finset.subset_union_right)
  have key := h.clamp hb hE' (two dv) (two dw) ls lt
  let J : ℝ := ∫ z, Real.exp (-β * agree R (E₁ ∪ E₂) z (fold z)) *
    (v (reflectAlong 1 (fold z)) * v (shift σ (fold z)) *
      (w (reflectAlong 1 z) * w (shift σ z)) * ⟪s (fold z),t z⟫_ℝ) ∂P.map axial
  have val : pr P E (((trans Λ r)^n) (times M g)) (((trans Λ r)^n) (times M g)) =
      Real.exp (-β) * J := by
    rw [h.pr_times a f,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [e,hg,hg,fold_mirror,fold_shift σ0,agree_mirror,agree_shift]
    have q := agree_union R dis z (fold z)
    have x : Real.exp (-β * agree R E₁ z (fold z)) * Real.exp (-β * agree R E₂ z (fold z)) =
        Real.exp (-β) * Real.exp (-β * agree R (E₁ ∪ E₂) z (fold z)) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      linear_combination (-β) * q
    linear_combination (v (reflectAlong 1 (fold z)) * v (shift σ (fold z)) *
      (w (reflectAlong 1 z) * w (shift σ z)) * ⟪s (fold z),t z⟫_ℝ) * x
  have pw : 0 ≤ K * c^(2*n) := mul_nonneg hK (by rw [pow_mul]; positivity)
  have sq : J^2 ≤ (√C * (K * c^(2*n)))^2 := by
    rw [mul_pow,Real.sq_sqrt hC]
    refine key.trans ?_
    calc _ = C * ((∫ z, ⟪s (fold z),s z⟫_ℝ ∂P.map axial) *
        ∫ z, ⟪t (fold z),t z⟫_ℝ ∂P.map axial) := by simp only [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b hC
  have le := (le_abs_self J).trans (abs_le_of_sq_le_sq sq (by positivity))
  rw [val,mul_assoc]
  have p : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le)
  calc Real.exp (-β) * J ≤ Real.exp (-β) * (√C * (K * c^(2*n))) :=
        mul_le_mul_of_nonneg_left le (Real.exp_pos _).le
    _ ≤ 1 * (√C * (K * c^(2*n))) := mul_le_mul_of_nonneg_right p (by positivity)
    _ = _ := one_mul _

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
/-- A product of letters is a product of two dominated functions, one for each slice. -/
theorem word_split [DecidableEq Cell] {E₀ : Finset Cell} {p : C(Cell → G,ℝ)}
    (hp : p ∈ Submonoid.closure (letters R (E₀ ∪ E₀.image opp))) :
    ∃ (k l : ℕ) (v w : (Cell → G) → ℝ), Dom R E₀ k v ∧ Dom R E₀ l w ∧
      ∀ z, p z = v (fold z) * w z := by
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    obtain ⟨e,he,k,rfl⟩ := hp
    rcases Finset.mem_union.mp he with he | he
    · exact ⟨0,1,_,_,Dom.one,Dom.tone he k,fun z => (one_mul _).symm⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact ⟨1,0,_,_,Dom.tone hi k,Dom.one,fun z => (mul_one _).symm⟩
  | one => exact ⟨0,0,_,_,Dom.one,Dom.one,fun z => (mul_one _).symm⟩
  | mul p q _ _ a b =>
    obtain ⟨k,l,v,w,dv,dw,e⟩ := a
    obtain ⟨k',l',v',w',dv',dw',e'⟩ := b
    refine ⟨_,_,_,_,dv.mul dv',dw.mul dw',fun z => ?_⟩
    rw [ContinuousMap.mul_apply,e,e']
    ring

/-- **The growth of the states of the slices 0 and 1.** -/
theorem _root_.Theory.WilsonVacuum.Limit.seed [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 < β) (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) (sp : Split P Λ r c M)
    {S : Finset Cell} (hS : ∀ e ∈ S, e.2 ≠ 0 ∧ (e.1 0 = 0 ∨ e.1 0 = 1)) {g : C(Cell → G,ℝ)}
    (hg : Thru R S g) : Slow (pr P E) (Half E) (trans Λ r) c (times M g) := by
  classical
  let E₀ : Finset Cell := S.image fun e => if e.1 0 = 1 then e else opp e
  have hE : ∀ e ∈ E₀, e.1 0 = 1 ∧ e.2 ≠ 0 := fun e he => by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have a := hS i hi
    have b := opp_time i
    split_ifs with q
    · exact ⟨q,a.1⟩
    exact ⟨by omega,a.1⟩
  let S' := E₀ ∪ E₀.image opp
  have sub : S ⊆ S' := fun e he => by
    by_cases q : e.1 0 = 1
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,if_pos q⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨opp e,Finset.mem_image.mpr ⟨e,he,if_neg q⟩,opp_opp e⟩)
  refine h.dense_slow hr a f (T := S') (w := wall R β E₀) ?_ (fun z => (Real.exp_pos _).ne')
    (fun p hp => ?_) (hg.mono sub)
  · exact (agree_thru R E₀).map (g := fun t : ℝ => Real.exp (-β * t)) (by fun_prop)
  obtain ⟨k,l,v,w,dv,dw,e⟩ := word_split hp
  refine h.seed_word hb hr a f sp hE dv dw fun z => ?_
  rw [ContinuousMap.mul_apply,e]
  rfl

end

end
end Theory.WilsonRail
