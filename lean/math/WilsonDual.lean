import math.WilsonBinary
import math.WilsonWeighted

/-!
# The exponential moments of a walk

Let the current m be bounded by δ, and let S_T be the walk of T steps. Take an additional vector η
with the uniform distribution on the ball of radius ϑ. On the functions F(x,η) of the links with
x_a ≥ 0 the form

  ⟨F,H⟩ = ∫ dη E F(θx,η) H(x,η)      (`form`)

is positive semidefinite by reflection positivity. The operator

  (KF)(x,η) = exp⟨η,m(x)⟩ F(x',A(x)η)

moves F by one step, and K^T 1 = exp⟨η,S_T⟩ (`tilt_pow`). With cosh⟨η,m⟩ in place of the exponential
function it is symmetric, and with sinh⟨η,m⟩ it is antisymmetric (`push_adj`). So the bound of
T steps contains only the squares of ϑδ (`dual_bound` in `WilsonDualBound`).
-/

set_option autoImplicit false

namespace Theory.WilsonDual
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonField Theory.WilsonCarrier
open Theory.WilsonBinary Theory.WilsonWeighted
open scoped InnerProductSpace
noncomputable section

/-! ## The space and the operators -/

section
variable [Extra] {G : Type}

theorem needs_later {H A : Type} {a : Axis} {f : (Cell → H) → A}
    (h : Needs (fun e => 0 ≤ e.1 a) f) :
    Needs (fun e => 0 ≤ e.1 a) fun x => f (shift (unit a) x) :=
  needs_shift h (unit a) fun e h => by
    simp only [Pi.add_apply,unit,Pi.single_eq_same]
    omega

variable {E : Type} [TopologicalSpace G] [NormedAddCommGroup E]

/-- A continuous function of finitely many links with x_a ≥ 0 and of a vector. -/
def Nice (a : Axis) (F : (Cell → G) × E → ℝ) : Prop :=
  Continuous F ∧ Needs (A := E → ℝ) (fun e => 0 ≤ e.1 a) fun x η => F (x,η)

variable (G E) in
/-- The continuous functions of finitely many links with x_a ≥ 0 and of a vector. -/
def Space (a : Axis) : Submodule ℝ ((Cell → G) × E → ℝ) where
  carrier := {F | Nice a F}
  zero_mem' := ⟨continuous_const,∅,by simp,fun _ _ _ => rfl⟩
  add_mem' := fun ⟨c,n⟩ ⟨d,k⟩ =>
    ⟨c.add d,needs_two n k fun (u v : E → ℝ) (η : E) => u η + v η⟩
  smul_mem' := fun t _ ⟨c,n⟩ => ⟨c.const_smul t,needs_map n fun (u : E → ℝ) (η : E) => t * u η⟩

variable {a : Axis}

theorem nice (F : Space G E a) : Nice a F.1 := F.2

variable [Group G] [InnerProductSpace ℝ E] {A : (Cell → G) → E ≃ₗᵢ[ℝ] E} {m : (Cell → G) → E}

/-- One step with the weight κ. -/
def push (c : Cocycle a A m) (κ : Space G E a) : Space G E a →ₗ[ℝ] Space G E a where
  toFun F := ⟨fun y => κ.1 y * F.1 (shift (unit a) y.1,A y.1 y.2),
    (nice κ).1.mul ((nice F).1.comp (((shift_cont _).comp continuous_fst).prodMk c.contA)),
    needs_two (nice κ).2 (needs_two (needs_mono (q := fun e => 0 ≤ e.1 a) c.slabA fun _ h => h.1)
      (needs_later (nice F).2) fun (A : E ≃ₗᵢ[ℝ] E) (u : E → ℝ) (η : E) => u (A η))
      fun (k u : E → ℝ) (η : E) => k η * u η⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_left_comm _ _ _)

/-- The weight φ(⟨η,m(x)⟩). -/
def weight (c : Cocycle a A m) (φ : C(ℝ,ℝ)) : Space G E a :=
  ⟨fun y => φ ⟪y.2,m y.1⟫_ℝ,
    φ.continuous.comp (continuous_snd.inner (c.contm.comp continuous_fst)),
    needs_map (needs_mono (q := fun e => 0 ≤ e.1 a) c.slabm fun _ h => h.1)
      fun (v η : E) => φ ⟪η,v⟫_ℝ⟩

/-- The constant function 1. -/
def one : Space G E a := ⟨fun _ => 1,continuous_const,∅,by simp,fun _ _ _ => rfl⟩

theorem push_add (c : Cocycle a A m) (κ μ : Space G E a) :
    push c (κ + μ) = push c κ + push c μ :=
  LinearMap.ext fun _ => Subtype.ext (funext fun _ => add_mul _ _ _)

/-- **The powers of the weighted step.** -/
theorem tilt_pow (c : Cocycle a A m) (T : ℕ) (y : (Cell → G) × E) :
    (((push c (weight c ⟨Real.exp,Real.continuous_exp⟩))^T) one).1 y =
      Real.exp ⟪y.2,walk a A m T y.1⟫_ℝ := by
  induction T generalizing y with
  | zero =>
    rw [pow_zero,Module.End.one_apply,walk,inner_zero_right,Real.exp_zero]
    rfl
  | succ T ih =>
    rw [pow_succ',Module.End.mul_apply]
    change Real.exp ⟪y.2,m y.1⟫_ℝ * (((push c (weight c ⟨Real.exp,Real.continuous_exp⟩))^T) one).1
      (shift (unit a) y.1,A y.1 y.2) = _
    rw [ih,← Real.exp_add,walk,inner_add_right]
    congr 2
    have e := (A y.1).inner_map_map y.2 ((A y.1).symm (walk a A m T (shift (unit a) y.1)))
    rwa [LinearIsometryEquiv.apply_symm_apply] at e

end

/-! ## The law of a configuration and a vector -/

section
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The volume of the ball of radius ϑ. -/
def ball (ϑ : ℝ) : Measure E := volume.restrict (Metric.closedBall 0 ϑ)

instance ball_finite (ϑ : ℝ) : IsFiniteMeasure (ball E ϑ) :=
  isFiniteMeasure_restrict.mpr (isCompact_closedBall (0:E) ϑ).measure_lt_top.ne

variable {E}

theorem ball_turn (ϑ : ℝ) (A : E ≃ₗᵢ[ℝ] E) : MeasurePreserving A (ball E ϑ) (ball E ϑ) := by
  have h := A.measurePreserving.restrict_preimage
    (Metric.isClosed_closedBall (x := (0:E)) (ε := ϑ)).measurableSet
  rwa [A.preimage_closedBall,map_zero] at h

theorem ball_near (ϑ : ℝ) : ∀ᵐ η ∂ball E ϑ, ‖η‖ ≤ ϑ := by
  filter_upwards [ae_restrict_mem
    (Metric.isClosed_closedBall (x := (0:E)) (ε := ϑ)).measurableSet] with η h
  simpa using h

end

section
variable [Extra] {G N E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {a : Axis} {A : (Cell → G) → E ≃ₗᵢ[ℝ] E} {m : (Cell → G) → E} {ϑ : ℝ}

variable (E P ϑ) in
/-- The law of a configuration and an independent vector. -/
def pair : Measure ((Cell → G) × E) := P.prod (ball E ϑ)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [BorelSpace G] in
theorem pair_near [IsProbabilityMeasure P] : ∀ᵐ y ∂pair E P ϑ, ‖y.2‖ ≤ ϑ :=
  Measure.quasiMeasurePreserving_snd.ae (ball_near ϑ)

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem pair_int [IsProbabilityMeasure P] {f : (Cell → G) × E → ℝ} (cf : Continuous f) :
    Integrable f (pair E P ϑ) := by
  obtain ⟨C,hC⟩ := (isCompact_univ.prod (isCompact_closedBall (0:E) ϑ)).exists_bound_of_continuousOn
    cf.continuousOn
  have : IsFiniteMeasure (pair E P ϑ) := by unfold pair; infer_instance
  refine Integrable.of_bound cf.aestronglyMeasurable C ?_
  filter_upwards [pair_near] with y hy
  exact hC y ⟨Set.mem_univ _,by simpa using hy⟩

/-- The reflection of the configuration. -/
def mirror (a : Axis) (y : (Cell → G) × E) : (Cell → G) × E := (reflectAlong a y.1,y.2)

/-- The reflection of the slab with the transport of the vector. -/
def cross (a : Axis) (A : (Cell → G) → E ≃ₗᵢ[ℝ] E) (y : (Cell → G) × E) : (Cell → G) × E :=
  (turnSlab a 1 y.1,A y.1 y.2)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mirror_mirror (y : (Cell → G) × E) : mirror a (mirror a y) = y :=
  Prod.ext (along_along a y.1) rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
theorem mirror_cross (y : (Cell → G) × E) :
    mirror a (cross a A y) = (shift (unit a) y.1,A y.1 y.2) :=
  Prod.ext (by simp only [mirror,cross,turnSlab_one,along_along]) rfl

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem step_cross (c : Cocycle a A m) (y : (Cell → G) × E) :
    (shift (unit a) (cross a A y).1,A (cross a A y).1 (cross a A y).2) = mirror a y := by
  refine Prod.ext ?_ ?_
  · simp only [mirror,cross,shift_turnSlab,turnSlab_zero]
  · simp only [mirror,cross,c.turnA,LinearIsometryEquiv.symm_apply_apply]

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mirror_cont : Continuous (mirror (G := G) (E := E) a) :=
  ((along_cont a).comp continuous_fst).prodMk continuous_snd

theorem mirror_law (h : Limit R ν β P) :
    MeasurePreserving (mirror a) (pair E P ϑ) (pair E P ϑ) := by
  have := h.prob
  exact (h.along_law a).prod (MeasurePreserving.id _)

theorem cross_law (h : Limit R ν β P) (c : Cocycle a A m) :
    MeasurePreserving (cross a A) (pair E P ϑ) (pair E P ϑ) := by
  have := h.prob
  exact MeasurePreserving.skew_product ((h.along_law a).comp (h.translate _))
    c.contA.measurable (Filter.Eventually.of_forall fun x => (ball_turn ϑ (A x)).map_eq)

theorem step_law (h : Limit R ν β P) (c : Cocycle a A m) :
    MeasurePreserving (fun y : (Cell → G) × E => (shift (unit a) y.1,A y.1 y.2)) (pair E P ϑ)
      (pair E P ϑ) := by
  have k := (mirror_law (a := a) (E := E) (ϑ := ϑ) h).comp (cross_law h c)
  exact (funext mirror_cross : mirror a ∘ cross a A = _) ▸ k

end

/-! ## The form -/

section
variable [Extra] {G N E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {a : Axis} {A : (Cell → G) → E ≃ₗᵢ[ℝ] E} {m : (Cell → G) → E} {ϑ : ℝ}

omit [T2Space G] in
theorem form_int [IsProbabilityMeasure P] (F H : Space G E a) :
    Integrable (fun y => F.1 (mirror a y) * H.1 y) (pair E P ϑ) :=
  pair_int (((nice F).1.comp mirror_cont).mul (nice H).1)

/-- The form of reflection positivity. -/
def form (h : Limit R ν β P) (ϑ : ℝ) : Space G E a →ₗ[ℝ] Space G E a →ₗ[ℝ] ℝ :=
  have := h.prob
  LinearMap.mk₂ ℝ (fun F H => ∫ y, F.1 (mirror a y) * H.1 y ∂pair E P ϑ)
    (fun F F' H => by
      rw [← integral_add (form_int F H) (form_int F' H)]
      exact congrArg _ (funext fun y => add_mul _ _ _))
    (fun t F H => by
      rw [smul_eq_mul,← integral_const_mul]
      exact congrArg _ (funext fun y => mul_assoc _ _ _))
    (fun F H H' => by
      rw [← integral_add (form_int F H) (form_int F H')]
      exact congrArg _ (funext fun y => mul_add _ _ _))
    (fun t F H => by
      rw [smul_eq_mul,← integral_const_mul]
      exact congrArg _ (funext fun y => mul_left_comm _ _ _))

omit [T2Space G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem form_apply (h : Limit R ν β P) (F H : Space G E a) :
    form h ϑ F H = ∫ y, F.1 (mirror a y) * H.1 y ∂pair E P ϑ := rfl

theorem form_symm (h : Limit R ν β P) (F H : Space G E a) : form h ϑ F H = form h ϑ H F := by
  have := h.prob
  rw [form_apply,form_apply,← mean_comp (mirror_law (a := a) h) (form_int H F).aestronglyMeasurable]
  simp only [mirror_mirror,mul_comm]

/-- **The form is positive.** -/
theorem form_pos (h : Limit R ν β P) (F : Space G E a) : 0 ≤ form h ϑ F F := by
  have := h.prob
  obtain ⟨cF,s,up,use⟩ := nice F
  have i := form_int (P := P) (ϑ := ϑ) F F
  rw [form_apply]
  unfold pair at i ⊢
  rw [integral_prod_symm _ i]
  refine integral_nonneg fun η => ?_
  exact h.along_positive a (s := s) (F := ⟨fun x => F.1 (x,η),by fun_prop⟩) up fun x y k =>
    congrFun (use x y k) η

/-- **The adjoint of a weighted step.** -/
theorem push_adj (h : Limit R ν β P) (c : Cocycle a A m) {κ μ : Space G E a}
    (t : ∀ y, κ.1 (cross a A y) = μ.1 y) (F H : Space G E a) :
    form h ϑ (push c κ F) H = form h ϑ F (push c μ H) := by
  have := h.prob
  rw [form_symm,form_apply,form_apply,
    ← mean_comp (cross_law h c) (form_int H (push c κ F)).aestronglyMeasurable]
  refine congrArg _ (funext fun y => ?_)
  change H.1 (mirror a (cross a A y)) * (κ.1 (cross a A y) *
    F.1 (shift (unit a) (cross a A y).1,A (cross a A y).1 (cross a A y).2)) = _
  rw [mirror_cross,step_cross c,t]
  change _ = F.1 (mirror a y) * (μ.1 y * H.1 (shift (unit a) y.1,A y.1 y.2))
  ring

/-- The form is at most the mean square. -/
theorem form_le (h : Limit R ν β P) (F : Space G E a) :
    form h ϑ F F ≤ ∫ y, F.1 y^2 ∂pair E P ϑ := by
  have := h.prob
  have cF := (nice F).1
  have cM := mirror_cont (G := G) (E := E) (a := a)
  have i1 : Integrable (fun y => F.1 y^2) (pair E P ϑ) := pair_int (cF.pow 2)
  have i2 : Integrable (fun y => F.1 (mirror a y)^2) (pair E P ϑ) := pair_int ((cF.comp cM).pow 2)
  have e : ∫ y, F.1 (mirror a y)^2 ∂pair E P ϑ = ∫ y, F.1 y^2 ∂pair E P ϑ :=
    mean_comp (mirror_law h) i1.aestronglyMeasurable
  calc form h ϑ F F ≤ ∫ y, (F.1 (mirror a y)^2 + F.1 y^2) / 2 ∂pair E P ϑ :=
        integral_mono (form_int F F) ((i2.add i1).div_const 2) fun y => by
          dsimp only
          linarith only [two_mul_le_add_sq (F.1 (mirror a y)) (F.1 y)]
    _ = _ := by
      rw [integral_div,integral_add i2 i1,e]
      ring

/-- The growth of the mean square. -/
theorem push_grow (h : Limit R ν β P) (c : Cocycle a A m) {κ : Space G E a} {s : ℝ}
    (hs : ∀ y, ‖y.2‖ ≤ ϑ → |κ.1 y| ≤ s) (F : Space G E a) (n : ℕ) :
    ∫ y, (((push c κ)^n) F).1 y^2 ∂pair E P ϑ ≤ (∫ y, F.1 y^2 ∂pair E P ϑ) * s^(2*n) := by
  have := h.prob
  induction n with
  | zero => simp
  | succ n ih =>
    let H := ((push c κ)^n) F
    have cH := (nice H).1
    have i : Integrable (fun y => H.1 y^2) (pair E P ϑ) := pair_int (cH.pow 2)
    have cs : Continuous fun y : (Cell → G) × E => (shift (unit a) y.1,A y.1 y.2) :=
      ((shift_cont _).comp continuous_fst).prodMk c.contA
    have i' : Integrable (fun y : (Cell → G) × E => H.1 (shift (unit a) y.1,A y.1 y.2)^2)
      (pair E P ϑ) := pair_int ((cH.comp cs).pow 2)
    have e : ∫ y, H.1 (shift (unit a) y.1,A y.1 y.2)^2 ∂pair E P ϑ = ∫ y, H.1 y^2 ∂pair E P ϑ :=
      mean_comp (step_law h c) i.aestronglyMeasurable
    rw [pow_succ',Module.End.mul_apply]
    calc ∫ y, (push c κ H).1 y^2 ∂pair E P ϑ
        ≤ ∫ y, s^2 * H.1 (shift (unit a) y.1,A y.1 y.2)^2 ∂pair E P ϑ := by
          refine integral_mono_ae (pair_int ((nice _).1.pow 2)) (i'.const_mul _) ?_
          filter_upwards [pair_near] with y hy
          change (κ.1 y * H.1 (shift (unit a) y.1,A y.1 y.2))^2 ≤ _
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact sq_le_sq' (abs_le.mp (hs y hy)).1 (abs_le.mp (hs y hy)).2
      _ = s^2 * ∫ y, H.1 y^2 ∂pair E P ϑ := by rw [integral_const_mul,e]
      _ ≤ s^2 * ((∫ y, F.1 y^2 ∂pair E P ϑ) * s^(2*n)) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg s)
      _ = _ := by ring

end

end
end Theory.WilsonDual
