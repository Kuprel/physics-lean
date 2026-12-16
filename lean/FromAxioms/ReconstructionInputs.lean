import FromAxioms.TestExtension

/-!
# Measurements and calibration shared by the finite reconstruction

The public reconstruction imports the readout proofs. These definitions
and basic lemmas come first so that the readout proofs can use them.
-/
namespace FromAxioms.Reconstruction
noncomputable section
open StateCount ModelOperations Laboratory Symmetries PairTables

/-- A linear image with a normalized slice gives convex mixtures on
that slice. Faithfulness of the map is unnecessary. -/
theorem convex_of_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {A : StateCount.System} (C : A.Space →ₗ[ℝ] ℝ × V)
    (image : C '' A.cone = {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ S, v = t • ((1 : ℝ), x)}) :
    Convex ℝ S := by
  have lift (x : V) (hx : x ∈ S) : ((1:ℝ),x) ∈ C '' A.cone := by
    rw [image]
    exact ⟨1,zero_le_one,x,hx,(one_smul ℝ _).symm⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨u,hu,eu⟩ := lift x hx
  obtain ⟨v,hv,ev⟩ := lift y hy
  obtain ⟨t,_,z,hz,eq⟩ := image.subset
    ⟨a • u + b • v,A.plus (A.scale hu a ha) (A.scale hv b hb),rfl⟩
  rw [map_add,map_smul,map_smul,eu,ev] at eq
  have et : t = 1 := by simpa [hab] using (congrArg Prod.fst eq).symm
  rw [et,one_smul] at eq
  have out : a • x + b • y = z := congrArg Prod.snd eq
  exact out.symm ▸ hz

variable {F : ℕ → StateCount.System} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {S : Set V}
  (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S)

/-- This is a separate condition on available tests. A12 requires exact
attainment only for discrimination of two preparations. -/
def UniformClosure {W : Type*} [AddCommGroup W] [Module ℝ W]
    (states : Set W) (tests : Set (Module.Dual ℝ W)) : Prop :=
  ∀ e : Module.Dual ℝ W, Set.MapsTo e states (Set.Icc 0 1) →
    (∀ ε : ℝ, 0 < ε → ∃ f ∈ tests, ∀ x ∈ states, |f x - e x| < ε) → e ∈ tests

theorem available_of_limits {W : Type*} [AddCommGroup W] [Module ℝ W]
    (O : Operations W) (approx : SourceNode.Approximation O) (closed : UniformClosure O.states O.effects) :
    ∀ e : Module.Dual ℝ W, Set.MapsTo e O.states (Set.Icc 0 1) → e ∈ O.effects :=
  fun e valid => closed e valid (approx e valid)

def UnitOnBase {A : StateCount.System} (w : Apart.Weight A) (C : WeightedChart A S) : Prop :=
  ∀ x ∈ Apart.base w, (C.coords x).1 = 1

omit [FiniteDimensional ℝ V] in
theorem valid_rule (D : Dynamics L) (cal : UnitOnBase (L.tests 2).weight C) (e : V →ᵃ[ℝ] ℝ)
    (he : ∀ a ∈ S, 0 ≤ e a ∧ e a ≤ 1) :
    Set.MapsTo (homog C e) (observed D 2).states (Set.Icc 0 1) := by
  intro x hx
  obtain ⟨t,_,a,ha,eq⟩ := C.image.subset ⟨x,hx.1,rfl⟩
  have hw := cal x hx
  rw [eq] at hw
  change t * 1 = 1 at hw
  rw [mul_one] at hw
  rw [hw,one_smul] at eq
  rw [homog_unit C e eq]
  exact he a ha

open Filter Topology in
/-- Nonnegativity at a fixed vector survives uniform approximation on
normalized preparations. Each vector is a difference of cone elements. -/
theorem nonneg_of_approximation (D : Dynamics L) (approx : SourceNode.Approximation (observed D 2))
    (e : Module.Dual ℝ (F 2).Space)
    (valid : Set.MapsTo e (observed D 2).states (Set.Icc 0 1))
    (x : (F 2).Space) (h : ∀ f ∈ (L.tests 2).tests, 0 ≤ f x) : 0 ≤ e x := by
  choose f hf bound using fun n : ℕ => approx e valid (1 / ((n : ℝ) + 1)) (by positivity)
  have onBase (a) (ha : a ∈ Apart.base (L.tests 2).weight) :
      Tendsto (fun n => f n a) atTop (𝓝 (e a)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq]
    exact (bound n a ha).trans hn
  have onCone (a) (ha : a ∈ (F 2).cone) :
      Tendsto (fun n => f n a) atTop (𝓝 (e a)) := by
    by_cases az : a = 0
    · simp [az]
    obtain ⟨b,hb,eq⟩ := Apart.normalize (L.tests 2).weight ha az
    rw [eq]
    simp only [map_smul, smul_eq_mul]
    exact (onBase b hb).const_mul _
  obtain ⟨a,ha,b,hb,eq⟩ := (F 2).difference x
  have lim : Tendsto (fun n => f n x) atTop (𝓝 (e x)) := by
    rw [eq]
    simp only [map_sub]
    exact (onCone a ha).sub (onCone b hb)
  exact ge_of_tendsto lim (Eventually.of_forall fun n => h _ (hf n))

omit [FiniteDimensional ℝ V] in
/-- The approximation clause of A12 and calibration suffice for the
probability inequality. No exact test is needed here. -/
theorem positive_of_approximation (D : Dynamics L) (approx : SourceNode.Approximation (observed D 2))
    (cal : UnitOnBase (L.tests 2).weight C) : LocalOddsNonneg C (Laboratory.pair L) :=
  Laboratory.positive L C fun e he =>
    nonneg_of_approximation T L D approx _ (valid_rule T L C D cal e he)

omit [FiniteDimensional ℝ V] in
theorem exact_of_available (D : Dynamics L)
    (complete : ∀ e : Module.Dual ℝ (F 2).Space,
      Set.MapsTo e (observed D 2).states (Set.Icc 0 1) → e ∈ (observed D 2).effects)
    (cal : UnitOnBase (L.tests 2).weight C) : Laboratory.ExactBitTests L C :=
  fun e he => complete _ (valid_rule T L C D cal e he)

def ConstantLabel {X I : Type*} (K : Set X) (label : X → I) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, label x = label y

end
end FromAxioms.Reconstruction
