import math.WilsonTwoDecay

/-!
# The growth of a fixed vector function times functions of other slices

In `math.WilsonSeed`, `math.WilsonQuiet`, `math.WilsonPeel` and `math.WilsonSlices` the growth of
g(z) M under a transport is studied for a constant vector M. Here M is replaced by a continuous
function Ψ(z) of finitely many links. Suppose that ⟪Ψ(θz),Λ²ⁿ(z) Ψ(s²ⁿz)⟫ is a pairing of the later
slices with their mirror image, and that this pairing decays (`Halves`). Then g(z) Ψ(z) grows at
most like cⁿ for all functions g of the slices 0 and 1 (`Limit.lead_seed`). The average over a link
does not change the growth if neither the transport nor Ψ uses the slice of this link. So the same
growth holds for all functions g of the slices 0, …, T+1 if the transport and Ψ do not use the
slices 1, …, T (`Limit.lead_all`). The proofs are those of the modules above.
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonRail hiding Half
open scoped InnerProductSpace
noncomputable section

/-- The half space of the axis 1. -/
local notation "Half" => WilsonRail.Half

section
variable [Extra] {G E : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The vector function g(z) Ψ(z). -/
def lead (Ψ : C(Cell → G,E)) : C(Cell → G,ℝ) →ₗ[ℝ] C(Cell → G,E) where
  toFun g := ⟨fun z => g z • Ψ z,g.continuous.smul Ψ.continuous⟩
  map_add' _ _ := ContinuousMap.ext fun _ => add_smul _ _ _
  map_smul' c _ := ContinuousMap.ext fun _ => mul_smul c _ _

omit [Group G] in
theorem lead_apply (Ψ : C(Cell → G,E)) (g : C(Cell → G,ℝ)) (z : Cell → G) :
    lead Ψ g z = g z • Ψ z := rfl

omit [Group G] in
theorem lead_cont [CompactSpace G] (Ψ : C(Cell → G,E)) :
    Continuous fun g : C(Cell → G,ℝ) => lead Ψ g :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : C(Cell → G,ℝ) × (Cell → G) => p.1 p.2 • Ψ p.2
    fun_prop)

omit [Group G] in
theorem lead_sees [DecidableEq Cell] {Ψ : C(Cell → G,E)} {B S : Finset Cell} (b : Sees B Ψ)
    {g : C(Cell → G,ℝ)} (u : Sees S g) : Sees (S ∪ B) (lead Ψ g) := fun x y k => by
  rw [lead_apply,lead_apply,u x y fun e he => k e (Finset.mem_union_left _ he),
    b x y fun e he => k e (Finset.mem_union_right _ he)]

/-- The coefficient of the transport by 2n steps between Ψ and its mirror image. -/
def coef (Ψ : C(Cell → G,E)) (Λ : (Cell → G) → E →L[ℝ] E) (r n : ℕ) (z : Cell → G) : ℝ :=
  ⟪Ψ (reflectAlong 1 z),climb Λ r (2*n) z (Ψ (shift (ahead (2*n*r)) z))⟫_ℝ

variable [IsTopologicalGroup G]

theorem coef_cont (Ψ : C(Cell → G,E)) {Λ : (Cell → G) → E →L[ℝ] E} (hΛ : Continuous Λ) (r n : ℕ) :
    Continuous (coef Ψ Λ r n) := by
  have cr := along_cont (G := G) 1
  have cs := shift_cont (G := G) (ahead (2*n*r))
  have cc := climb_cont hΛ r (2*n)
  exact (Ψ.continuous.comp cr).inner (cc.clm_apply (Ψ.continuous.comp cs))

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The coefficients are pairings of two functions of the later slices, whose reflected norms have
a product of order c⁴ⁿ. -/
def Halves (P : Measure (Cell → G)) (Λ : (Cell → G) → E →L[ℝ] E) (r : ℕ) (c : ℝ)
    (Ψ : C(Cell → G,E)) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∃ s t : C(Cell → G,F), Late s ∧ Late t ∧
    (∀ z, coef Ψ Λ r n z = ⟪s (fold z),t z⟫_ℝ) ∧
      (∫ z, ⟪s (fold z),s z⟫_ℝ ∂P.map axial) * (∫ z, ⟪t (fold z),t z⟫_ℝ ∂P.map axial) ≤
        (K * c^(2*n))^2

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

/-- All functions of the matrices at the links S, times Ψ, grow at most like cⁿ. -/
def Led [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Measure (Cell → G)) [IsProbabilityMeasure P] (Λ : C(Cell → G,E →L[ℝ] E)) (r : ℕ) (c : ℝ)
    (Ψ : C(Cell → G,E)) (S : Finset Cell) : Prop :=
  ∀ g : C(Cell → G,ℝ), Thru R S g → Slow (pr P E) (Half E) (trans Λ r) c (lead Ψ g)

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {r : ℕ} {Λ : C(Cell → G,E →L[ℝ] E)} {c : ℝ} {Ψ : C(Cell → G,E)} {B : Finset Cell}

omit [Nonempty N] in
/-- The norm after n steps of the transport. -/
theorem _root_.Theory.WilsonVacuum.Limit.pr_lead [IsProbabilityMeasure P] (h : Limit R ν β P)
    (a : Ahead Λ) (f : Faces r Λ Λ) (Ψ : C(Cell → G,E)) (g : C(Cell → G,ℝ)) (n : ℕ) :
    pr P E (((trans Λ r)^n) (lead Ψ g)) (((trans Λ r)^n) (lead Ψ g)) =
      ∫ z, g (reflectAlong 1 z) * g (shift (ahead (2*n*r)) z) * coef Ψ Λ r n z
        ∂P.map axial := by
  rw [(h.frame a f).double,pr_apply]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [trans_pow,lead_apply,lead_apply,map_smul,real_inner_smul_left,real_inner_smul_right]
  exact (mul_assoc _ _ _).symm

/-- **It is enough to consider products of letters, with any weight which has no zeros.** -/
theorem _root_.Theory.WilsonVacuum.Limit.lead_dense [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) (bs : Sees B Ψ) {T : Finset Cell}
    {w : C(Cell → G,ℝ)}
    (hw : Thru R T w) (nz : ∀ z, w z ≠ 0)
    (H : ∀ p ∈ Submonoid.closure (letters R T),
      Slow (pr P E) (Half E) (trans Λ r) c (lead Ψ (w * p))) {g : C(Cell → G,ℝ)}
    (hg : Thru R T g) : Slow (pr P E) (Half E) (trans Λ r) c (lead Ψ g) := by
  classical
  have F := h.frame a f
  have poly {p : C(Cell → G,ℝ)} (hp : p ∈ Algebra.adjoin ℝ (letters R T)) :
      Slow (pr P E) (Half E) (trans Λ r) c (lead Ψ (w * p)) := by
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
  have cw : Continuous fun p : C(Cell → G,ℝ) => lead Ψ (w * p) :=
    (lead_cont Ψ).comp (continuous_const.mul continuous_id)
  have seen {p : C(Cell → G,ℝ)} (hp : Sees T p) : Sees (T ∪ B) (lead Ψ (w * p)) :=
    lead_sees bs fun x y q => congrArg₂ (· * ·) (hw.sees x y q) (hp x y q)
  rw [← e]
  refine Slow.limit F (l := 𝓝[Algebra.adjoin ℝ (letters R T)] k)
    (f := fun p => lead Ψ (w * p)) (I := (T ∪ B).sup size) (a.enter hr (seen tk.sees) le_rfl) ?_
      fun n => ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact ⟨a.enter hr (seen (adjoin_sees R hp)) le_rfl,poly hp⟩
  exact (((slow_cont n).comp cw).tendsto k).mono_left nhdsWithin_le_nhds

/-- Two dominated functions with the weight of the plaquettes. -/
theorem _root_.Theory.WilsonVacuum.Limit.lead_word [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 < β) (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) (bs : Sees B Ψ)
    (sp : Halves P Λ r c Ψ F) {E₀ : Finset Cell} (hE : ∀ e ∈ E₀, e.1 0 = 1 ∧ e.2 ≠ 0) {k l : ℕ}
    {v w : (Cell → G) → ℝ}
    (dv : Dom R E₀ k v) (dw : Dom R E₀ l w) {g : C(Cell → G,ℝ)}
    (hg : ∀ z, g z = Real.exp (-β * agree R E₀ z (fold z)) * (v (fold z) * w z)) :
    Slow (pr P E) (Half E) (trans Λ r) c (lead Ψ g) := by
  classical
  let S := E₀ ∪ E₀.image opp
  have u : Sees (S ∪ B) (lead Ψ g) := lead_sees bs fun x y q => by
    have x' : ∀ e ∈ E₀, x e = y e := fun e he => q e (Finset.mem_union_left _ he)
    have y' : ∀ e ∈ E₀, fold x e = fold y e := fun e he =>
      q _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
    rw [hg,hg,agree_reads R E₀ x y (fold x) (fold y) x' y',dw.sees x y x',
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
  have val : pr P E (((trans Λ r)^n) (lead Ψ g)) (((trans Λ r)^n) (lead Ψ g)) =
      Real.exp (-β) * J := by
    rw [h.pr_lead a f,← integral_const_mul]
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

/-- **The growth of the states of the slices 0 and 1.** -/
theorem _root_.Theory.WilsonVacuum.Limit.lead_seed [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 < β) (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) (bs : Sees B Ψ)
    (sp : Halves P Λ r c Ψ F) {S : Finset Cell} (hS : ∀ e ∈ S, e.2 ≠ 0 ∧ (e.1 0 = 0 ∨ e.1 0 = 1))
    {g : C(Cell → G,ℝ)}
    (hg : Thru R S g) : Slow (pr P E) (Half E) (trans Λ r) c (lead Ψ g) := by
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
  refine h.lead_dense hr a f bs (T := S') (w := wall R β E₀) ?_ (fun z => (Real.exp_pos _).ne')
    (fun p hp => ?_) (hg.mono sub)
  · exact (agree_thru R E₀).map (g := fun t : ℝ => Real.exp (-β * t)) (by fun_prop)
  obtain ⟨k,l,v,w,dv,dw,e⟩ := word_split hp
  refine h.lead_word hb hr a f bs sp hE dv dw fun z => ?_
  rw [ContinuousMap.mul_apply,e]
  rfl

omit [Nonempty N] in
/-- The values at configurations with trivial time links determine the growth. -/
theorem _root_.Theory.WilsonVacuum.Limit.lead_quiet [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) (bs : Sees B Ψ) {S : Finset Cell}
    {φ ψ : C(Cell → G,ℝ)}
    (u : Sees S φ) (e : ∀ z, φ (quiet z) = ψ (quiet z))
    (s : Slow (pr P E) (Half E) (trans Λ r) c (lead Ψ ψ)) :
    Slow (pr P E) (Half E) (trans Λ r) c (lead Ψ φ) := by
  classical
  refine s.congr (h.frame a f) ⟨_,a.enter hr (lead_sees bs u) le_rfl⟩
    (Eventually.of_forall fun n => ?_)
  rw [← map_sub,h.pr_lead a f]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [axial_quiet P] with z hz
  have q : (φ - ψ) (reflectAlong 1 z) = 0 := by
    rw [← hz,← quiet_along,ContinuousMap.sub_apply,e,sub_self]
  rw [q,zero_mul,zero_mul]
  rfl

omit [Nonempty N] in
/-- **An average over a link which the transport does not use.** -/
theorem _root_.Theory.WilsonVacuum.Limit.lead_null [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) (bs : Sees B Ψ) {e : Cell} (he : e.2 ≠ 0)
    (far : ∀ i ∈ B, i.1 0 ≠ e.1 0) (calm : Calm Λ (e.1 0)) {S : Finset Cell} {g : C(Cell → G,ℝ)}
    (u : Sees S g)
    (z : ∀ z, heat R β ν e g z = 0) :
    ∀ᶠ n in atTop, pr P E (((trans Λ r)^n) (lead Ψ g)) (((trans Λ r)^n) (lead Ψ g)) = 0 := by
  classical
  filter_upwards [eventually_gt_atTop (S.sup size + size e)] with n hn
  rw [h.pr_lead a f]
  have cr := along_cont (G := G) 1
  have cc := coef_cont Ψ Λ.continuous r n
  let σ : Axis → ℤ := ahead (2*n*r)
  have σ0 : σ 0 = 0 := ahead_time _
  have σ1 : σ 1 = ((2*n*r : ℕ) : ℤ) := ahead_side _
  let F : C(Cell → G,ℝ) := ⟨fun z => g (reflectAlong 1 z) * coef Ψ Λ r n z,by fun_prop⟩
  let H : C(Cell → G,ℝ) := g.comp (shiftMap σ)
  let e' : Cell := (e.1 + σ,e.2)
  have still (z : Cell → G) (x : G) : F (Function.update z e' x) = F z := by
    have a1 : climb Λ r (2*n) (Function.update z e' x) = climb Λ r (2*n) z := by
      refine calm.climb r (2*n) z e' x ?_ he
      change (e.1 + σ) 0 = e.1 0
      rw [Pi.add_apply,σ0,add_zero]
    have a2 : g (reflectAlong 1 (Function.update z e' x)) = g (reflectAlong 1 z) := by
      refine u _ _ fun i hi => ?_
      have ne : facing i ≠ e' := fun q => by
        have q1 : (facing i).1 1 = (e.1 + σ) 1 := congrArg (fun e : Cell => e.1 1) q
        rw [Pi.add_apply,σ1,facing_side] at q1
        have b1 := coord_le i 1
        have b2 := Finset.le_sup (f := size) hi
        have b3 := coord_le e 1
        have c1 : 2*n ≤ 2*n*r := Nat.le_mul_of_pos_right _ hr
        split_ifs at q1 <;> omega
      rw [mirror_apply,mirror_apply,Function.update_of_ne ne]
    have b1 : Ψ (reflectAlong 1 (Function.update z e' x)) = Ψ (reflectAlong 1 z) :=
      bs _ _ fun i hi => by
        have ne : facing i ≠ e' := fun q => far i hi (by
          have q0 : (facing i).1 0 = (e.1 + σ) 0 := congrArg (fun e : Cell => e.1 0) q
          rwa [facing_time,Pi.add_apply,σ0,add_zero] at q0)
        rw [mirror_apply,mirror_apply,Function.update_of_ne ne]
    have b2 : Ψ (shift σ (Function.update z e' x)) = Ψ (shift σ z) := bs _ _ fun i hi => by
      have ne : moved σ i ≠ e' := fun q => far i hi (by
        have q0 : (i.1 + σ) 0 = (e.1 + σ) 0 := congrArg (fun e : Cell => e.1 0) q
        rwa [Pi.add_apply,Pi.add_apply,σ0,add_zero,add_zero] at q0)
      exact Function.update_of_ne ne _ _
    change g (reflectAlong 1 (Function.update z e' x)) *
      ⟪Ψ (reflectAlong 1 (Function.update z e' x)),climb Λ r (2*n) (Function.update z e' x)
        (Ψ (shift σ (Function.update z e' x)))⟫_ℝ = _
    rw [a1,a2,b1,b2]
    rfl
  obtain ⟨s,_,v⟩ := a.climb r (2*n)
  have uses : Uses (s ∪ (S ∪ B).image facing ∪ (S ∪ B).image (moved σ)) (F*H) := fun x y k => by
    have a1 := v x y fun i hi =>
      k i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
    have a2 : g (reflectAlong 1 x) = g (reflectAlong 1 y) := u _ _ fun i hi => by
      rw [mirror_apply,mirror_apply,k _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hi))))]
    have a3 : g (shift σ x) = g (shift σ y) := u _ _ fun i hi =>
      k _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hi)))
    have b2 : Ψ (reflectAlong 1 x) = Ψ (reflectAlong 1 y) := bs _ _ fun i hi => by
      rw [mirror_apply,mirror_apply,k _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hi))))]
    have b3 : Ψ (shift σ x) = Ψ (shift σ y) := bs _ _ fun i hi =>
      k _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hi)))
    have b4 : coef Ψ Λ r n x = coef Ψ Λ r n y := by
      change ⟪Ψ (reflectAlong 1 x),climb Λ r (2*n) x (Ψ (shift σ x))⟫_ℝ =
        ⟪Ψ (reflectAlong 1 y),climb Λ r (2*n) y (Ψ (shift σ y))⟫_ℝ
      rw [a1,b2,b3]
    change g _ * coef Ψ Λ r n x * g (shift σ x) = g _ * coef Ψ Λ r n y * g (shift σ y)
    rw [a2,a3,b4]
  have key := h.axial_heat (e := e') he uses
  have zero (z' : Cell → G) : heat R β ν e' (F*H) z' = 0 := by
    have k : heat R β ν e' H z' = 0 := (heat_moved R β ν σ e g z').symm.trans (z _)
    rw [heat_mul R β ν e' F H still,ContinuousMap.mul_apply,k,mul_zero]
  simp only [zero,integral_zero] at key
  rw [key]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change _ = g _ * coef Ψ Λ r n z * g (shift σ z)
  ring

omit [Nonempty N] in
theorem _root_.Theory.WilsonVacuum.Limit.lead_heat [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) (bs : Sees B Ψ) {e : Cell} (he : e.2 ≠ 0)
    (far : ∀ i ∈ B, i.1 0 ≠ e.1 0) (calm : Calm Λ (e.1 0)) {S : Finset Cell} {g : C(Cell → G,ℝ)}
    (u : Sees S g) :
    Slow (pr P E) (Half E) (trans Λ r) c (lead Ψ (heat R β ν e g)) ↔
      Slow (pr P E) (Half E) (trans Λ r) c (lead Ψ g) := by
  classical
  have F := h.frame a f
  have v := heat_sees (R := R) (β := β) (ν := ν) u e
  have w : Sees (S ∪ nearby unit e) (g - heat R β ν e g) := fun x y k =>
    congrArg₂ (· - ·) (u.mono Finset.subset_union_left x y k) (v x y k)
  have n := h.lead_null hr a f bs he far calm w (heat_heat e g)
  have enter {ψ : C(Cell → G,ℝ)} {S : Finset Cell} (u : Sees S ψ) :
      ∃ I : ℕ, ((trans Λ r)^I) (lead Ψ ψ) ∈ Half E :=
    ⟨_,a.enter hr (lead_sees bs u) le_rfl⟩
  constructor
  · intro s
    refine s.congr F (enter u) ?_
    rw [← map_sub]
    exact n
  intro s
  refine s.congr F (enter v) ?_
  filter_upwards [n] with n hn
  have q : lead Ψ (heat R β ν e g) - lead Ψ g = -lead Ψ (g - heat R β ν e g) := by
    rw [map_sub,neg_sub]
  rw [q]
  simp only [map_neg,LinearMap.neg_apply,neg_neg]
  exact hn

/-- **The step from a link to its neighbour.** -/
theorem _root_.Theory.WilsonVacuum.Limit.lead_peel [IsProbabilityMeasure P]
    (h : Limit R ν β P) (hb : 0 < β) (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ)
    (bs : Sees B Ψ) {S : Finset Cell} (hS : ∀ i ∈ S, i.2 ≠ 0) {e q : Cell} (he : e ∈ S)
    (hq : q.2 ≠ 0)
    (ne : q ≠ e) (far : ∀ i ∈ B, i.1 0 ≠ e.1 0) (calm : Calm Λ (e.1 0)) {p₀ : (Axis → ℤ) × Plane}
    (h₀ : p₀ ∈ around unit e)
    (face : ∀ z : Cell → G, R.trace ((grid unit).face p₀ (quiet z)) = R.trace (z e * (z q)⁻¹))
    (near : ∀ p ∈ around unit e, p ≠ p₀ → ∀ i ∈ (grid unit).links p, i.2 ≠ 0 → i ∈ S)
    (s : Led R P Λ r c Ψ S) : Led R P Λ r c Ψ (insert q S) := by
  have es : e.2 ≠ 0 := hS e he
  let T := insert q (S.erase e)
  have Ts : ∀ i ∈ T, i.2 ≠ 0 := fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hq
    exact hS i (Finset.mem_of_mem_erase hi)
  -- values at the links of S ∪ {q} after a change of the link e
  have val {x y : Cell → G} (k : ∀ i ∈ T, R.ρ (x i) = R.ρ (y i)) (u : G) :
      ∀ i ∈ insert q S, R.ρ (Function.update (quiet x) e u i) =
        R.ρ (Function.update (quiet y) e u i) := fun i hi => by
    by_cases g : i = e
    · subst g
      rw [Function.update_self,Function.update_self]
    have m : i ∈ T := by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨g,hi⟩)
    rw [Function.update_of_ne g,Function.update_of_ne g,quiet_space _ (Ts i m),
      quiet_space _ (Ts i m),k i m]
  have calmq (x : Cell → G) (u : G) :
      quiet (Function.update (quiet x) e u) = Function.update (quiet x) e u := by
    rw [quiet_update _ es,quiet_quiet]
  have wall (x : Cell → G) (u : G) : bond R β e (Function.update (quiet x) e u) =
      Real.exp (-β * (1 - R.trace (u * (x q)⁻¹))) *
        Real.exp (rest R β e p₀ (Function.update (quiet x) e u)) := by
    have k := face (Function.update (quiet x) e u)
    rw [calmq,Function.update_self,Function.update_of_ne ne,quiet_space _ hq] at k
    rw [bond_rest R β h₀,k]
  have rst {x y : Cell → G} (k : ∀ i ∈ S, R.ρ (x i) = R.ρ (y i)) :
      rest R β e p₀ (quiet x) = rest R β e p₀ (quiet y) := by
    unfold rest
    refine congrArg (-β * ·) (Finset.sum_congr rfl fun p hp => ?_)
    obtain ⟨n,m⟩ := Finset.mem_erase.mp hp
    rw [face_fiber R p fun i hi => ?_]
    by_cases t : i.2 = 0
    · rw [quiet_time _ t,quiet_time _ t]
    rw [quiet_space _ t,quiet_space _ t,k i (near p m n i hi t)]
  have wall_fiber {x y : Cell → G} (k : ∀ i ∈ T, R.ρ (x i) = R.ρ (y i)) (u : G) :
      bond R β e (Function.update (quiet x) e u) = bond R β e (Function.update (quiet y) e u) := by
    have a1 := rst (x := Function.update (quiet x) e u) (y := Function.update (quiet y) e u)
      fun i hi => val k u i (Finset.mem_insert_of_mem hi)
    have a2 : R.trace (u * (x q)⁻¹) = R.trace (u * (y q)⁻¹) := trace_fiber R (by
      rw [map_mul,map_mul,rho_inv R (k q (Finset.mem_insert_self _ _))])
    rw [calmq,calmq] at a1
    rw [wall,wall,a1,a2]
  -- the average of a function of S ∪ {q}
  have avg {g : C(Cell → G,ℝ)} (hg : Thru R (insert q S) g) :
      Thru R T fun z => heat R β ν e g (quiet z) := by
    refine ⟨(heat R β ν e g).continuous.comp quiet_cont,fun x y k => ?_⟩
    simp only [heat_apply,wall_fiber k,hg.fiber _ _ (val k _)]
  let quietMap : C(Cell → G,Cell → G) := ⟨quiet,quiet_cont⟩
  -- the mass of the weight
  have cm : Continuous fun z : Cell → G => ∫ u, bond R β e (Function.update (quiet z) e u) ∂ν :=
    (average_cont ν (f := fun (x : Cell → G) (u : G) => bond R β e (Function.update x e u))
      ((bond_cont R β e).comp (set_cont e))).comp quiet_cont
  let W : C(Cell → G,ℝ) := ⟨fun z => Real.exp (-β) /
      ∫ u, bond R β e (Function.update (quiet z) e u) ∂ν,
    continuous_const.div cm fun z => (heat_mass R β ν e (quiet z)).ne'⟩
  have tW : Thru R T W := ⟨W.continuous,fun x y k => by
    change Real.exp (-β) / ∫ u, bond R β e (Function.update (quiet x) e u) ∂ν =
      Real.exp (-β) / ∫ u, bond R β e (Function.update (quiet y) e u) ∂ν
    simp only [wall_fiber k]⟩
  have all : Led R P Λ r c Ψ T := by
    intro g hg
    refine h.lead_dense hr a f bs tW (fun z => (div_pos (Real.exp_pos _)
      (heat_mass R β ν e (quiet z))).ne') (fun p hp => ?_) hg
    obtain ⟨γ,tγ,w,hw,ew⟩ := word_link hp
    obtain ⟨b,fb,eb⟩ := onto R ν hb hw
    let J : C(Cell → G,ℝ) := ⟨fun z => γ z * b (z e) * Real.exp (-rest R β e p₀ (quiet z)),
      (γ.continuous.mul (b.continuous.comp (continuous_apply e))).mul
        (((rest_cont R β e p₀).comp quiet_cont).neg.rexp)⟩
    have tJ : Thru R S J := ⟨J.continuous,fun x y k => by
      change γ x * b (x e) * Real.exp (-rest R β e p₀ (quiet x)) =
        γ y * b (y e) * Real.exp (-rest R β e p₀ (quiet y))
      rw [tγ.fiber x y fun i hi => k i (Finset.mem_of_mem_erase hi),fb _ _ (k e he),rst k]⟩
    have s1 := (h.lead_heat (c := c) hr a f bs es far calm tJ.sees).mpr (s J tJ)
    have eq (z : Cell → G) : (W * p) z = heat R β ν e J (quiet z) := by
      rw [ContinuousMap.mul_apply,ew,heat_apply]
      have i (u : G) : bond R β e (Function.update (quiet z) e u) *
          J (Function.update (quiet z) e u) =
            γ z * Real.exp (-β) * (b u * Real.exp (β * R.trace (u * (z q)⁻¹))) := by
        change _ * (γ (Function.update (quiet z) e u) * b (Function.update (quiet z) e u e) *
          Real.exp (-rest R β e p₀ (quiet (Function.update (quiet z) e u)))) = _
        have g1 : γ (Function.update (quiet z) e u) = γ z := tγ.fiber _ _ fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
            quiet_space _ (hS i (Finset.mem_of_mem_erase hi))]
        have g2 : Real.exp (rest R β e p₀ (Function.update (quiet z) e u)) *
            Real.exp (-rest R β e p₀ (Function.update (quiet z) e u)) = 1 := by
          rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
        have g3 : Real.exp (-β * (1 - R.trace (u * (z q)⁻¹))) =
            Real.exp (-β) * Real.exp (β * R.trace (u * (z q)⁻¹)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [wall,calmq,g1,Function.update_self,g3]
        linear_combination (Real.exp (-β) * Real.exp (β * R.trace (u * (z q)⁻¹)) * γ z * b u) * g2
      simp only [i]
      rw [integral_const_mul,← warm_apply,eb]
      change Real.exp (-β) / _ * _ = _
      ring
    exact h.lead_quiet hr a f bs (S := T) (φ := W*p) (ψ := heat R β ν e J)
      (fun x y k => congrArg₂ (· * ·) (tW.sees x y k)
        (adjoin_sees R (Submonoid.closure_le.mpr (Algebra.subset_adjoin (R := ℝ)
          (s := letters R T)) hp) x y k))
      (fun z => by rw [eq,quiet_quiet]) s1
  intro g hg
  have t := avg hg
  have s2 := all (⟨_,t.cont⟩ : C(Cell → G,ℝ)) ⟨t.cont,t.fiber⟩
  have u : Sees (insert q S ∪ nearby unit e) (heat R β ν e g) := heat_sees hg.sees e
  exact (h.lead_heat hr a f bs es far calm hg.sees).mp (h.lead_quiet hr a f bs u
    (fun z => by
      change _ = heat R β ν e g (quiet (quiet z))
      rw [quiet_quiet]) s2)

omit [T2Space G] [Nonempty N] [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
  [FiniteDimensional ℝ E] in
theorem Led.mono [IsProbabilityMeasure P] {S T : Finset Cell} (s : Led R P Λ r c Ψ T)
    (h : S ⊆ T) : Led R P Λ r c Ψ S := fun g hg => s g (hg.mono h)

/-- One more slice. -/
theorem _root_.Theory.WilsonVacuum.Limit.lead_up [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 < β) (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) (bs : Sees B Ψ) {b : ℤ}
    (b0 : 1 ≤ b) (far : ∀ i ∈ B, i.1 0 ≠ b) (calm : Calm Λ b)
    (s : ∀ S : Finset Cell, (∀ i ∈ S, i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ b) →
      Led R P Λ r c Ψ S) (S : Finset Cell)
    (hS : ∀ i ∈ S, i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ b+1) : Led R P Λ r c Ψ S := by
  classical
  suffices k : ∀ F : Finset Cell, (∀ i ∈ F, i.2 ≠ 0 ∧ i.1 0 = b+1) → ∀ L : Finset Cell,
      (∀ i ∈ L, i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ b) → Led R P Λ r c Ψ (L ∪ F) by
    refine (k (S.filter fun i => i.1 0 = b+1) (fun i hi => ?_)
      (S.filter fun i => i.1 0 ≤ b) fun i hi => ?_).mono fun i hi => ?_
    · obtain ⟨m,t⟩ := Finset.mem_filter.mp hi
      exact ⟨(hS i m).1,t⟩
    · obtain ⟨m,t⟩ := Finset.mem_filter.mp hi
      exact ⟨(hS i m).1,(hS i m).2.1,t⟩
    obtain ⟨_,_,t⟩ := hS i hi
    rcases (show i.1 0 ≤ b ∨ i.1 0 = b+1 by omega) with t | t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,t⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,t⟩)
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _ L hL
    rw [Finset.union_empty]
    exact s L hL
  | insert q F _ ih =>
    intro hF L hL
    obtain ⟨qs,qt⟩ := hF q (Finset.mem_insert_self _ _)
    let e : Cell := (q.1 - unit 0,q.2)
    have es : e.2 ≠ 0 := qs
    have eq : above e = q := Prod.ext (sub_add_cancel _ _) rfl
    have et : e.1 0 = b := by
      have := above_time e
      rw [eq,qt] at this
      omega
    let L' : Finset Cell := L ∪ insert e
      ((nearby unit e).filter fun i => i.2 ≠ 0 ∧ i.1 0 ≤ b)
    have near {p : (Axis → ℤ) × Plane} (hp : p ∈ around unit e) {i : Cell}
        (hi : i ∈ (grid unit).links p) : b - 1 ≤ i.1 0 ∧ i.1 0 ≤ b + 1 := by
      have := links_close p hi ((mem_around unit e p).mp hp) 0
      omega
    have hL' : ∀ i ∈ L', i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ b := fun i hi => by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hL i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨es,by omega,by omega⟩
      obtain ⟨m,t,u⟩ := Finset.mem_filter.mp hi
      obtain ⟨p,hp,k⟩ := Finset.mem_biUnion.mp m
      have := near hp k
      exact ⟨t,by omega,u⟩
    have hF' : ∀ i ∈ F, i.2 ≠ 0 ∧ i.1 0 = b+1 := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have k := h.lead_peel hb hr a f bs (S := L' ∪ F) (e := e) (q := q) (p₀ := upright e es) (c := c)
      (fun i hi => ?_) ?_ qs ?_ (et ▸ far) (et ▸ calm) (mem_upright e es)
      (fun z => by rw [face_upright,eq]) (fun p hp np i hi is => ?_) (ih hF' L' hL')
    · refine k.mono fun i hi => ?_
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)
    · rcases Finset.mem_union.mp hi with hi | hi
      · exact (hL' i hi).1
      exact (hF' i hi).1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · intro k
      have : q.1 0 = e.1 0 := congrArg (fun e : Cell => e.1 0) k
      omega
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,hi⟩,is,?_⟩)))
    by_contra! t
    have := near hp hi
    exact np (upright_unique ((mem_around unit e p).mp hp) hi es is (by omega))

/-- **The growth of all functions between the rails.** -/
theorem _root_.Theory.WilsonVacuum.Limit.lead_all [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 < β) (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) (bs : Sees B Ψ)
    (sp : Halves P Λ r c Ψ F) (T : ℕ) (far : ∀ i ∈ B, ∀ t : ℤ, 1 ≤ t → t ≤ T → i.1 0 ≠ t)
    (calm : ∀ t : ℤ, 1 ≤ t → t ≤ T → Calm Λ t) (S : Finset Cell)
    (hS : ∀ i ∈ S, i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ T+1) : Led R P Λ r c Ψ S := by
  induction T generalizing S with
  | zero =>
    refine fun g hg => h.lead_seed hb hr a f bs sp (fun i hi => ?_) hg
    obtain ⟨p,q,t⟩ := hS i hi
    exact ⟨p,by push_cast at t; omega⟩
  | succ T ih =>
    refine h.lead_up hb hr a f bs (b := T+1) (by omega)
      (fun i hi => far i hi _ (by omega) (by push_cast; rfl))
      (calm _ (by omega) (by push_cast; rfl))
      (fun S hS => ih
        (fun i hi t a b => far i hi t a (by push_cast; omega))
        (fun t a b => calm t a (by push_cast; omega)) S hS) S fun i hi => ?_
    have := hS i hi
    push_cast at this
    exact this

end

end
end Theory.WilsonScreening
