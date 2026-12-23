import math.WilsonAxial
import math.WilsonVacuumAxes
import math.WilsonMoves

/-!
# The law of the axial configuration

Let P be an infinite-volume limit at any real β, and let Q be the law of `axial x`. Then Q is
invariant under the translations and the reflections which fix the axis 0 pointwise
(`Limit.axial_shift`, `Limit.axial_mirror`), and under changes of gauge which do not depend on
time (`Limit.axial_gauge`). It is reflection positive in the planes of sites orthogonal to every
other axis, for all functions of finitely many links (`Limit.axial_positive`). It satisfies the
conditional equations of the Wilson weight for every spatial link (`Limit.axial_heat`). Gauge
invariance of the observables is not needed, because the gauge is fixed.
-/

set_option autoImplicit false

namespace Theory.WilsonAxial
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonStrongCoupling Theory.WilsonCharge
noncomputable section

/-! ## The links which determine the axial configuration -/

section
variable [Extra]

/-- The time links between time 0 and v. -/
def column (v : Axis → ℤ) : Finset Cell :=
  (Finset.Icc (-((v 0).natAbs : ℤ)) (v 0).natAbs).image fun t => (Function.update v 0 t,0)

/-- The links which determine the axial configuration at e. -/
def trail (e : Cell) : Finset Cell := {e} ∪ (column e.1 ∪ column (e.1 + unit e.2))

theorem mem_column {v : Axis → ℤ} {i : Cell} (h : i ∈ column v) :
    i.2 = 0 ∧ ∀ a, a ≠ 0 → i.1 a = v a := by
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨rfl,fun a ha => Function.update_of_ne ha _ _⟩

theorem trail_right {a : Axis} (ha : a ≠ 0) {e i : Cell} (h : i ∈ trail e) (p : 0 ≤ e.1 a) :
    0 ≤ i.1 a := by
  have u : 0 ≤ (e.1 + unit e.2) a := by
    simp only [Pi.add_apply,unit,Pi.single_apply]
    split_ifs <;> omega
  rcases Finset.mem_union.mp h with h | h
  · rwa [Finset.mem_singleton.mp h]
  rcases Finset.mem_union.mp h with h | h
  · rwa [(mem_column h).2 a ha]
  rwa [(mem_column h).2 a ha]

variable {G : Type} [Group G]

theorem line_column {x y : Cell → G} {v : Axis → ℤ} (h : ∀ i ∈ column v, x i = y i) :
    line x v = line y v :=
  line_local fun t ht => h _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr (by omega)))

theorem axial_trail {x y : Cell → G} {e : Cell} (h : ∀ i ∈ trail e, x i = y i) :
    axial x e = axial y e := by
  rw [axial,axial,regauge_apply,regauge_apply,
    line_column fun i hi => h i (Finset.mem_union_right _ (Finset.mem_union_left _ hi)),
    line_column fun i hi => h i (Finset.mem_union_right _ (Finset.mem_union_right _ hi)),
    h e (Finset.mem_union_left _ (Finset.mem_singleton_self e))]

theorem axial_uses {A : Type} {s : Finset Cell} {F : (Cell → G) → A}
    (hF : ∀ x y, (∀ e ∈ s, x e = y e) → F x = F y) (x y : Cell → G)
    (h : ∀ e ∈ s.biUnion trail, x e = y e) : F (axial x) = F (axial y) :=
  hF _ _ fun e he => axial_trail fun i hi => h i (Finset.mem_biUnion.mpr ⟨e,he,hi⟩)

/-- A new value at a spatial link changes the axial configuration at this link only. -/
theorem axial_update (x : Cell → G) {e : Cell} (he : e.2 ≠ 0) (g : G) :
    axial (Function.update x e g) =
      Function.update (axial x) e (line x e.1 * g * (line x (e.1 + unit e.2))⁻¹) := by
  have l : line (Function.update x e g) = line x := by
    funext v
    refine line_local fun t _ => Function.update_of_ne (fun h => he ?_) _ _
    exact (congrArg Prod.snd h).symm
  funext i
  rw [axial,regauge_apply,l]
  by_cases h : i = e
  · subst h
    rw [Function.update_self,Function.update_self]
  rw [Function.update_of_ne h,Function.update_of_ne h,axial,regauge_apply]

end

/-! ## The symmetries -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

omit [CompactSpace G] [T2Space G] in
/-- A symmetry of the state which commutes with the axial gauge is a symmetry of its law. -/
theorem semi {f g : (Cell → G) → Cell → G} (hf : MeasurePreserving f P P) (hg : Continuous g)
    (h : ∀ x, axial (f x) = g (axial x)) : MeasurePreserving g (P.map axial) (P.map axial) := by
  have ca := axial_cont (G := G)
  refine ⟨hg.measurable,?_⟩
  rw [Measure.map_map hg.measurable ca.measurable,show g ∘ axial = axial ∘ f from
    funext fun x => (h x).symm,← Measure.map_map ca.measurable hf.measurable,hf.map_eq]

omit [CompactSpace G] [T2Space G] in
theorem axial_mean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {f : (Cell → G) → E} (hf : Continuous f) :
    ∫ z, f z ∂P.map axial = ∫ x, f (axial x) ∂P :=
  integral_map (axial_cont (G := G)).measurable.aemeasurable hf.aestronglyMeasurable

omit [ν.IsHaarMeasure] [CompactSpace G] [T2Space G] in
omit [IsProbabilityMeasure ν] in
theorem _root_.Theory.WilsonVacuum.Limit.axial_prob (h : Limit R ν β P) :
    IsProbabilityMeasure (P.map axial) := by
  have := h.prob
  exact Measure.isProbabilityMeasure_map (axial_cont (G := G)).measurable.aemeasurable

theorem _root_.Theory.WilsonVacuum.Limit.axial_shift (h : Limit R ν β P) {a : Axis → ℤ}
    (ha : a 0 = 0) : MeasurePreserving (shift a) (P.map axial) (P.map axial) :=
  semi (h.translate a) (shift_cont a) (WilsonAxial.axial_shift a ha)

theorem _root_.Theory.WilsonVacuum.Limit.axial_gauge (h : Limit R ν β P)
    (g : (Axis → ℤ) → G) :
    MeasurePreserving (regauge fun v => g (base v)) (P.map axial) (P.map axial) :=
  semi (h.regauge g) (regauge_cont _) (axial_regauge g)

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  in
theorem along_cont (a : Axis) : Continuous (reflectAlong (G := G) a) := by
  refine continuous_pi fun e => ?_
  unfold reflectAlong
  split_ifs
  · exact (continuous_apply _).inv
  exact continuous_apply _

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem along_along (a : Axis) (x : Cell → G) : reflectAlong a (reflectAlong a x) = x := by
  rw [← reflect_turn,← reflect_turn,turn_turn,reflect_reflect,turn_turn]

theorem _root_.Theory.WilsonVacuum.Limit.along_law (h : Limit R ν β P) (a : Axis) :
    MeasurePreserving (reflectAlong a) P P := by
  have e : (reflectAlong a : (Cell → G) → Cell → G) =
      turn (swap a) ∘ reflect ∘ turn (swap a) := funext fun x => (reflect_turn a x).symm
  rw [e]
  exact (h.turn _).comp (h.reflective.reflected.comp (h.turn _))

theorem _root_.Theory.WilsonVacuum.Limit.axial_mirror (h : Limit R ν β P) {a : Axis}
    (ha : a ≠ 0) : MeasurePreserving (reflectAlong a) (P.map axial) (P.map axial) :=
  semi (h.along_law a) (along_cont a) (axial_along ha)

/-- Reflection positivity in the planes of sites orthogonal to the axis a. -/
theorem _root_.Theory.WilsonVacuum.Limit.along_positive (h : Limit R ν β P) (a : Axis)
    {s : Finset Cell} {F : C(Cell → G,ℝ)} (up : ∀ e ∈ s, 0 ≤ e.1 a) (u : Uses s F) :
    0 ≤ ∫ x, F (reflectAlong a x) * F x ∂P := by
  classical
  have ct := turn_cont (A := ℤ) (G := G) (swap a)
  have cr := reflect_cont (G := G)
  have p := h.reflective.positive (s.image (relabel (swap a)))
    (F.comp ⟨turn (swap a),ct⟩) (fun e he => by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      change 0 ≤ i.1 (swap a 0)
      rw [Equiv.swap_apply_left]
      exact up i hi) (fun x y q => u _ _ fun e he =>
        q _ (Finset.mem_image_of_mem (relabel (swap a)) he))
  refine p.trans_eq ?_
  rw [← mean_real (h.turn (swap a)) (f := fun x => F.comp ⟨turn (swap a),ct⟩ (reflect x) *
    F.comp ⟨turn (swap a),ct⟩ x) (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change F (turn (swap a) (reflect (turn (swap a) x))) * F (turn (swap a) (turn (swap a) x)) = _
  rw [reflect_turn,turn_turn]

/-- **The axial law is reflection positive along every axis other than 0.** -/
theorem _root_.Theory.WilsonVacuum.Limit.axial_positive (h : Limit R ν β P) {a : Axis}
    (ha : a ≠ 0) {s : Finset Cell} {F : C(Cell → G,ℝ)} (up : ∀ e ∈ s, 0 ≤ e.1 a)
    (u : Uses s F) : 0 ≤ ∫ z, F (reflectAlong a z) * F z ∂P.map axial := by
  classical
  have ca := axial_cont (G := G)
  have cr := along_cont (G := G) a
  rw [axial_mean (by fun_prop)]
  simp only [← axial_along ha]
  exact h.along_positive a (s := s.biUnion trail) (F := F.comp ⟨axial,ca⟩) (fun i hi => by
    obtain ⟨e,he,hi⟩ := Finset.mem_biUnion.mp hi
    exact trail_right ha hi (up e he)) (axial_uses u)

end

/-! ## The conditional equations -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  {β : ℝ} {P : Measure (Cell → G)}

variable (R ν β) in
/-- The weighted integral over the link e. -/
def pour (e : Cell) (f : (Cell → G) → ℝ) (x : Cell → G) : ℝ :=
  ∫ g, bond R β e (Function.update x e g) * f (Function.update x e g) ∂ν

theorem pour_cont (e : Cell) {f : (Cell → G) → ℝ} (hf : Continuous f) :
    Continuous (pour R ν β e f) :=
  average_cont ν (f := fun x g => bond R β e (Function.update x e g) *
    f (Function.update x e g)) (((bond_cont R β e).mul hf).comp (set_cont e))

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [BorelSpace G] [IsProbabilityMeasure ν] in
theorem pour_update (e : Cell) (f : (Cell → G) → ℝ) (x : Cell → G) (g : G) :
    pour R ν β e f (Function.update x e g) = pour R ν β e f x := by
  simp only [pour,Function.update_idem]

theorem heat_pour (e : Cell) (f : C(Cell → G,ℝ)) (x : Cell → G) :
    heat R β ν e f x = pour R ν β e f x / pour R ν β e (fun _ => 1) x := by
  rw [heat_apply]
  simp only [pour,mul_one]

theorem pour_pos (e : Cell) (x : Cell → G) : 0 < pour R ν β e (fun _ => 1) x := by
  simpa only [pour,mul_one] using heat_mass R β ν e x

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem bond_load (e : Cell) (x : Cell → G) :
    bond R β e x = Real.exp (-load R β (around unit e) x) := by
  unfold bond load Theory.WilsonPair.cost
  rw [← Finset.mul_sum,neg_mul]

theorem heat_uses {e : Cell} {s : Finset Cell} {f : C(Cell → G,ℝ)} (u : Uses s f) :
    Uses (s ∪ nearby unit e) (heat R β ν e f) := by
  intro x y h
  have k (g : G) (i : Cell) (hi : i ∈ s ∪ nearby unit e) :
      Function.update x e g i = Function.update y e g i := by
    by_cases q : i = e
    · subst q; rw [Function.update_self,Function.update_self]
    rw [Function.update_of_ne q,Function.update_of_ne q,h i hi]
  have a (g : G) : bond R β e (Function.update x e g) = bond R β e (Function.update y e g) :=
    bond_local R β e fun i hi => k g i (Finset.mem_union_right _ hi)
  have b (g : G) : f (Function.update x e g) = f (Function.update y e g) :=
    u _ _ fun i hi => k g i (Finset.mem_union_left _ hi)
  rw [heat_apply,heat_apply]
  simp only [a,b]

variable [ν.IsHaarMeasure]

/-- The state before the weight at the link e is divided out. -/
theorem _root_.Theory.WilsonVacuum.Limit.pour_mean (h : Limit R ν β P) (e : Cell)
    {s : Finset Cell} {f : C(Cell → G,ℝ)} (u : Uses s f) :
    ∫ x, pour R ν β e f x / bond R β e x ∂P = ∫ x, f x ∂P := by
  classical
  have hp := h.prob
  have cb := bond_cont R β e
  have cs := set_cont (G := G) e
  have b0 (x : Cell → G) : 0 < bond R β e x := Real.exp_pos _
  let F (g : G) (x : Cell → G) : ℝ := bond R β e (Function.update x e (x e * g)) *
    f (Function.update x e (x e * g)) / bond R β e x
  have cm : Continuous fun p : G × (Cell → G) => Function.update p.2 e (p.2 e * p.1) :=
    cs.comp (continuous_snd.prodMk (((continuous_apply e).comp continuous_snd).mul continuous_fst))
  have cF : Continuous (Function.uncurry F) := by
    refine Continuous.div ?_ (cb.comp continuous_snd) fun p => (b0 _).ne'
    exact (cb.comp cm).mul (f.continuous.comp cm)
  have each (g : G) : ∫ x, F g x ∂P = ∫ x, f x ∂P := by
    rw [← h.move (S := {e}) (B := around unit e) (by simp) (fun _ => g) u]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have a : x * fill {e} (fun _ => g) = Function.update x e (x e * g) := by
      funext i
      by_cases q : i = e
      · subst q; simp [fill]
      simp [fill,q]
    dsimp only [F]
    rw [a,bond_load,bond_load,sub_eq_add_neg,Real.exp_add,Real.exp_neg (load R β _ x)]
    field_simp
  have swap := integral_integral_swap (μ := ν) (ν := P) (f := F)
    (cF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp only [each,integral_const,probReal_univ,one_smul] at swap
  rw [swap]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [F]
  rw [integral_div]
  congr 1
  exact (integral_mul_left_eq_self (μ := ν) (fun g => bond R β e (Function.update x e g) *
    f (Function.update x e g)) (x e)).symm

/-- **The conditional equations hold in every limit, at every real β.** -/
theorem _root_.Theory.WilsonVacuum.Limit.heat_mean (h : Limit R ν β P) (e : Cell)
    {s : Finset Cell} {f : C(Cell → G,ℝ)} (u : Uses s f) :
    ∫ x, heat R β ν e f x ∂P = ∫ x, f x ∂P := by
  classical
  rw [← h.pour_mean e (heat_uses u),← h.pour_mean e u]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  congr 1
  have a (g : G) : heat R β ν e f (Function.update x e g) = heat R β ν e f x := by
    rw [heat_pour,heat_pour,pour_update,pour_update]
  conv_lhs => rw [pour]
  simp only [a]
  rw [integral_mul_const,heat_pour,mul_div_assoc']
  have p := pour_pos (R := R) (ν := ν) (β := β) e x
  have q : ∫ g, bond R β e (Function.update x e g) ∂ν = pour R ν β e (fun _ => 1) x := by
    simp only [pour,mul_one]
  rw [q,mul_div_cancel_left₀ _ p.ne']

omit [SecondCountableTopology G] [T2Space G] in
theorem pour_axial {e : Cell} (he : e.2 ≠ 0) (f : (Cell → G) → ℝ) (x : Cell → G) :
    pour R ν β e (fun y => f (axial y)) x = pour R ν β e f (axial x) := by
  have : ν.IsMulRightInvariant := haar_right ν
  have b (y : Cell → G) : bond R β e y = bond R β e (axial y) := by
    rw [bond_load,bond_load,axial,load_regauge]
  unfold pour
  simp only [b (Function.update x e _),axial_update x he]
  have l := integral_mul_left_eq_self (μ := ν) (fun g => bond R β e (Function.update (axial x) e
    (g * (line x (e.1 + unit e.2))⁻¹)) * f (Function.update (axial x) e
      (g * (line x (e.1 + unit e.2))⁻¹))) (line x e.1)
  have r := integral_mul_right_eq_self (μ := ν) (fun g => bond R β e
    (Function.update (axial x) e g) * f (Function.update (axial x) e g))
      (line x (e.1 + unit e.2))⁻¹
  exact l.trans r

/-- **The conditional equations of the axial law.** They hold for the spatial links. -/
theorem _root_.Theory.WilsonVacuum.Limit.axial_heat (h : Limit R ν β P) {e : Cell}
    (he : e.2 ≠ 0) {s : Finset Cell} {f : C(Cell → G,ℝ)} (u : Uses s f) :
    ∫ z, heat R β ν e f z ∂P.map axial = ∫ z, f z ∂P.map axial := by
  classical
  have ca := axial_cont (G := G)
  rw [axial_mean (heat R β ν e f).continuous,axial_mean f.continuous]
  refine Eq.trans ?_ (h.heat_mean e (f := f.comp ⟨axial,ca⟩) (axial_uses u))
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [heat_pour,heat_pour,← pour_axial he,← pour_axial he]
  rfl

end

end
end Theory.WilsonAxial
