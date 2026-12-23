import math.WilsonRail

/-!
# States of the slices 0 and 1

Let ψ = f(z) M, where f is a continuous function of the matrices of finitely many spatial links at
the times 0 and 1, and M is a constant vector. Its growth under a transport Λ is at most the
growth of ⟪M,Λⁿ(z) M⟫, if the latter is a pairing of the later slices with their mirror image
(`Limit.seed`). The plaquettes between the times 0 and 1 give the weight exp(-β agree). With this
weight the polynomials in the links at the two ends cost only a constant factor (`Limit.clamp`),
which does not depend on the distance of the two ends.
-/

set_option autoImplicit false

namespace Theory.WilsonRail
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open scoped InnerProductSpace
noncomputable section

section
variable [Extra] {G : Type} {A B : Type*}

/-- A function of finitely many spatial links at the times 1, 2, … -/
def Late (f : (Cell → G) → A) : Prop :=
  ∃ s : Finset Cell, (∀ e ∈ s, e.2 ≠ 0 ∧ 1 ≤ e.1 0) ∧ Sees s f

theorem Late.map {f : (Cell → G) → A} (h : Late f) (g : A → B) : Late fun z => g (f z) := by
  obtain ⟨s,hs,u⟩ := h
  exact ⟨s,hs,fun x y k => congrArg g (u x y k)⟩

theorem Late.pair {f : (Cell → G) → A} {g : (Cell → G) → B} (h : Late f) (k : Late g) :
    Late fun z => (f z,g z) := by
  classical
  obtain ⟨s,hs,u⟩ := h
  obtain ⟨t,ht,v⟩ := k
  exact ⟨s ∪ t,fun e he => (Finset.mem_union.mp he).elim (hs e) (ht e),fun x y k =>
    Prod.ext (u x y fun e he => k e (Finset.mem_union_left _ he))
      (v x y fun e he => k e (Finset.mem_union_right _ he))⟩

theorem Late.shift {f : (Cell → G) → A} (h : Late f) {a : Axis → ℤ} (ha : a 0 = 0) :
    Late fun z => f (shift a z) := by
  classical
  obtain ⟨s,hs,u⟩ := h
  refine ⟨s.image (moved a),fun e he => ?_,fun x y k =>
    u _ _ fun e he => k _ (Finset.mem_image_of_mem _ he)⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  refine ⟨(hs i hi).1,?_⟩
  change 1 ≤ (i.1 + a) 0
  rw [Pi.add_apply,ha,add_zero]
  exact (hs i hi).2

theorem fold_mirror [Group G] (z : Cell → G) :
    fold (reflectAlong 1 z) = reflectAlong 1 (fold z) := by
  have n : (0 : Axis) ≠ 1 := Ne.symm WilsonMidplane.apart
  have e (e : Cell) : facing (opp e) = opp (facing e) := by
    refine Prod.ext ?_ rfl
    simp only [facing,opp,Function.update_of_ne n,Function.update_of_ne n.symm]
    exact Function.update_comm n _ _ _
  funext i
  rw [mirror_apply,fold,mirror_apply,e]
  rfl

theorem fold_shift {a : Axis → ℤ} (ha : a 0 = 0) (z : Cell → G) :
    fold (shift a z) = shift a (fold z) := by
  funext e
  refine congrArg z (Prod.ext (funext fun k => ?_) rfl)
  by_cases h : k = 0
  · subst h; simp [opp,ha]
  simp [opp,h]

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (G) in
/-- The vector functions of the later slices. -/
def Lates (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    Submodule ℝ C(Cell → G,F) where
  carrier := {f | Late f}
  zero_mem' := ⟨∅,by simp,fun _ _ _ => rfl⟩
  add_mem' h k := (Late.pair h k).map fun p => p.1 + p.2
  smul_mem' c _ h := Late.map h (c • ·)

omit [FiniteDimensional ℝ F] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [Nonempty N] [CompactSpace G] in
omit [Group G] [TopologicalSpace G] in
theorem inner_reads {s : (Cell → G) → F} {T : Finset Cell} (u : Sees T s) :
    Reads T fun a b => ⟪s a,s b⟫_ℝ := fun a a' b b' x y => by
  dsimp only
  rw [u a a' x,u b b' y]

variable (R) in
omit [SecondCountableTopology G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Nonempty N] in
theorem agree_cont (E : Finset Cell) : Continuous fun z : Cell → G => agree R E z (fold z) := by
  unfold agree
  refine continuous_const.add (continuous_finsetSum _ fun e _ => continuous_const.add
    (R.cont_trace.comp ?_))
  have a : Continuous fun z : Cell → G => fold z e := continuous_apply (opp e)
  exact (continuous_apply e).mul a.inv

/-- A dominated function costs a constant factor. -/
theorem _root_.Theory.WilsonVacuum.Limit.clamp_diag [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 < β) {E : Finset Cell} (hE : ∀ e ∈ E, e.1 0 = 1 ∧ e.2 ≠ 0) {k : ℕ}
    {v : (Cell → G) → ℝ} (d : Dom R E k v) {s : C(Cell → G,F)} (ls : Late s) :
    ∫ z, Real.exp (-β * agree R E z (fold z)) * (v (fold z) * v z * ⟪s (fold z),s z⟫_ℝ)
        ∂P.map axial ≤ (Nat.factorial k : ℝ) / β^k * ∫ z, ⟪s (fold z),s z⟫_ℝ ∂P.map axial := by
  classical
  obtain ⟨T,hT,u⟩ := ls
  have sq := squares_inner s.continuous
  have hU : ∀ e ∈ E ∪ T, e.2 ≠ 0 ∧ 1 ≤ e.1 0 := fun e he => by
    rcases Finset.mem_union.mp he with he | he
    · exact ⟨(hE e he).2,(hE e he).1.ge⟩
    exact hT e he
  have a := h.fold_weighted hb.le hE hU (d.under.mul sq) (fun a a' b b' x y => by
    have x' e (he : e ∈ E) := x e (Finset.mem_union_left _ he)
    have y' e (he : e ∈ E) := y e (Finset.mem_union_left _ he)
    rw [agree_reads R E a a' b b' x' y',d.sees a a' x',d.sees b b' y',
      u a a' fun e he => x e (Finset.mem_union_right _ he),
      u b b' fun e he => y e (Finset.mem_union_right _ he)])
  have b := h.fold_term hb.le hE hT sq (inner_reads u) k
  have cv := fold_cont (G := G)
  have cA := agree_cont R E
  have cd := d.cont
  have hk : 0 < β^k / (Nat.factorial k : ℝ) := by positivity
  let I (z : Cell → G) : ℝ := ⟪s z,s (fold z)⟫_ℝ *
    (agree R E z (fold z) ^ k * Real.exp (-β * agree R E z (fold z)))
  let J (z : Cell → G) : ℝ := Real.exp (-β * agree R E z (fold z)) *
    (v (fold z) * v z * ⟪s (fold z),s z⟫_ℝ)
  have cI : Continuous I := by fun_prop
  have cJ : Continuous J := by fun_prop
  have c : ∫ z, J z ∂P.map axial ≤ ∫ z, I z ∂P.map axial := by
    rw [← sub_nonneg,← integral_sub (whole_int _ cI) (whole_int _ cJ)]
    refine a.trans_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
    change (agree R E z (fold z) ^ k - v z * v (fold z)) * ⟪s z,s (fold z)⟫_ℝ *
      Real.exp (-β * agree R E z (fold z)) = I z - J z
    simp only [I,J]
    rw [real_inner_comm (s z)]
    ring
  have e : ∫ z, ⟪s z,s (fold z)⟫_ℝ ∂P.map axial = ∫ z, ⟪s (fold z),s z⟫_ℝ ∂P.map axial :=
    integral_congr_ae (Eventually.of_forall fun z => real_inner_comm _ _)
  rw [← inv_div,← e]
  exact c.trans ((le_inv_mul_iff₀ hk).mpr b)

variable (R β) in
/-- The weight of the plaquettes at the links of E. -/
def wall (E : Finset Cell) : C(Cell → G,ℝ) :=
  ⟨fun z => Real.exp (-β * agree R E z (fold z)),((agree_cont R E).const_mul _).rexp⟩

/-- The slices 1, 2, … in the place of 0, -1, … -/
def foldMap : C(Cell → G,Cell → G) := ⟨fold,fold_cont⟩

omit [FiniteDimensional ℝ F] in
omit [Extra] in
theorem scaled (c a b : ℝ) (x y : F) : c * ⟪a • x,b • y⟫_ℝ = c * (a * b * ⟪x,y⟫_ℝ) := by
  rw [real_inner_smul_left,real_inner_smul_right]
  ring

/-- **The two ends of a transport cost a constant factor.** -/
theorem _root_.Theory.WilsonVacuum.Limit.clamp [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 < β) {E : Finset Cell} (hE : ∀ e ∈ E, e.1 0 = 1 ∧ e.2 ≠ 0) {k l : ℕ}
    {v w : (Cell → G) → ℝ} (dv : Dom R E k v) (dw : Dom R E l w) {s t : C(Cell → G,F)}
    (ls : Late s) (lt : Late t) :
    (∫ z, Real.exp (-β * agree R E z (fold z)) * (v (fold z) * w z * ⟪s (fold z),t z⟫_ℝ)
      ∂P.map axial)^2 ≤
        ((Nat.factorial k : ℝ) / β^k * ∫ z, ⟪s (fold z),s z⟫_ℝ ∂P.map axial) *
          ((Nat.factorial l : ℝ) / β^l * ∫ z, ⟪t (fold z),t z⟫_ℝ ∂P.map axial) := by
  classical
  let φ : C(Cell → G,F) := ⟨fun z => v z • s z,dv.cont.smul s.continuous⟩
  let ψ : C(Cell → G,F) := ⟨fun z => w z • t z,dw.cont.smul t.continuous⟩
  let B : C(Cell → G,F) →ₗ[ℝ] C(Cell → G,F) →ₗ[ℝ] ℝ := duo (P.map axial) (wall R β E) foldMap
  have hE' : ∀ e ∈ E, e.2 ≠ 0 ∧ 1 ≤ e.1 0 := fun e he => ⟨(hE e he).2,(hE e he).1.ge⟩
  have lφ : φ ∈ Lates G F := (Late.pair ⟨E,hE',dv.sees⟩ ls).map fun p => p.1 • p.2
  have lψ : ψ ∈ Lates G F := (Late.pair ⟨E,hE',dw.sees⟩ lt).map fun p => p.1 • p.2
  have cA := (agree_squares R E).cont
  have symm : B φ ψ = B ψ φ := by
    obtain ⟨T,hT,u⟩ := Late.pair lφ lψ
    have a := h.fold_swap hb.le (S := E ∪ T) (fun e he =>
      (Finset.mem_union.mp he).elim (hE' e) (hT e))
      (q := fun a b => Real.exp (-β * agree R E a b) * ⟪φ b,ψ a⟫_ℝ)
      ((cA.const_mul _).rexp.mul ((φ.continuous.comp continuous_snd).inner
        (ψ.continuous.comp continuous_fst))) (fun a a' b b' x y => by
          have p : φ a = φ a' ∧ ψ a = ψ a' :=
            Prod.ext_iff.mp (u a a' fun e he => x e (Finset.mem_union_right _ he))
          have q : φ b = φ b' ∧ ψ b = ψ b' :=
            Prod.ext_iff.mp (u b b' fun e he => y e (Finset.mem_union_right _ he))
          dsimp only
          rw [agree_reads R E a a' b b' (fun e he => x e (Finset.mem_union_left _ he))
            fun e he => y e (Finset.mem_union_left _ he),p.2,q.1])
    refine a.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    change Real.exp (-β * agree R E (fold z) z) * ⟪φ z,ψ (fold z)⟫_ℝ =
      Real.exp (-β * agree R E z (fold z)) * ⟪ψ (fold z),φ z⟫_ℝ
    rw [(agree_squares R E).symmetric,real_inner_comm]
  have pos : ∀ f ∈ Lates G F, 0 ≤ B f f := by
    rintro f ⟨T,hT,u⟩
    refine (h.fold_weighted hb.le hE hT (squares_inner f.continuous) (inner_reads u)).trans_eq
      (integral_congr_ae (Eventually.of_forall fun z => ?_))
    change ⟪f z,f (fold z)⟫_ℝ * Real.exp (-β * agree R E z (fold z)) =
      Real.exp (-β * agree R E z (fold z)) * ⟪f (fold z),f z⟫_ℝ
    rw [real_inner_comm,mul_comm]
  have c := schwarz symm pos lφ lψ
  have e1 : B φ ψ = ∫ z, Real.exp (-β * agree R E z (fold z)) *
      (v (fold z) * w z * ⟪s (fold z),t z⟫_ℝ) ∂P.map axial :=
    integral_congr_ae (Eventually.of_forall fun z => scaled _ _ _ _ _)
  have e2 : B φ φ = ∫ z, Real.exp (-β * agree R E z (fold z)) *
      (v (fold z) * v z * ⟪s (fold z),s z⟫_ℝ) ∂P.map axial :=
    integral_congr_ae (Eventually.of_forall fun z => scaled _ _ _ _ _)
  have e3 : B ψ ψ = ∫ z, Real.exp (-β * agree R E z (fold z)) *
      (w (fold z) * w z * ⟪t (fold z),t z⟫_ℝ) ∂P.map axial :=
    integral_congr_ae (Eventually.of_forall fun z => scaled _ _ _ _ _)
  have d1 := (e2.symm ▸ h.clamp_diag hb hE dv ls : B φ φ ≤ _)
  have d2 := (e3.symm ▸ h.clamp_diag hb hE dw lt : B ψ ψ ≤ _)
  rw [← e1]
  exact c.trans (mul_le_mul d1 d2 (pos ψ lψ) ((pos φ lφ).trans d1))

end

end
end Theory.WilsonRail
