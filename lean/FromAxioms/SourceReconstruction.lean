import FromAxioms.TestExtension

/-! # Finite reconstruction with deterministic measurements as inputs -/
namespace FromAxioms.Reconstruction
open StateCount ModelOperations QubitFromModel QuantumTheory ThreeDimensions
open PairFromModel Matrix TwoBits Turns
noncomputable section

/-- The cone already has addition and nonnegative scaling. -/
theorem preparations {S : StateCount.System} (w : Apart.Weight S) (O : Operations S.Space)
    (h : O.states = Apart.base w) : SourceNode.A1 O := by
  unfold SourceNode.A1
  rw [h]
  exact Apart.base_convex w

/-- The explicit preparation mix parameter of the laboratory theorem
can be discharged using the weighted chart. -/
theorem chart_mix {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {A : StateCount.System} (C : WeightedChart A S) : Convex ℝ S := by
  have lift (x : V) (hx : x ∈ S) : ((1:ℝ),x) ∈ C.coords '' A.cone := by
    rw [C.image]
    exact ⟨1,zero_le_one,x,hx,(one_smul ℝ _).symm⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨u,hu,eu⟩ := lift x hx
  obtain ⟨v,hv,ev⟩ := lift y hy
  obtain ⟨t,_,z,hz,eq⟩ := C.image.subset
    ⟨a • u + b • v,A.plus (A.scale hu a ha) (A.scale hv b hb),rfl⟩
  rw [map_add,map_smul,map_smul,eu,ev] at eq
  have et : t = 1 := by simpa [hab] using (congrArg Prod.fst eq).symm
  rw [et,one_smul] at eq
  have out : a • x + b • y = z := congrArg Prod.snd eq
  exact out.symm ▸ hz

/-- Composition is part of the Submonoid type, even before any
reconstruction hypotheses are supplied. -/
theorem composes {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V) :
    SourceNode.A2 (O.changes : Set (Module.End ℝ V)) :=
  fun _ hf _ hg => O.changes.mul_mem hf hg

/-- The mixed state and the composite test can be constructed
independently. No other laboratory structure is used. -/
theorem prepare_then_test {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W)
    (mix : SourceNode.A1 O) (seq : SourceNode.A2 (O.changes : Set (Module.End ℝ W)))
    (test : SourceNode.A3 O) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    {x y : W} (hx : x ∈ O.states) (hy : y ∈ O.states)
    {f g : Module.End ℝ W} (hf : f ∈ O.changes) (hg : g ∈ O.changes)
    {e : Module.Dual ℝ W} (he : e ∈ O.effects) :
    a • x + b • y ∈ O.states ∧ e ∘ₗ (f ∘ₗ g) ∈ O.effects ∧
      e (f (g (a • x + b • y))) = a * e (f (g x)) + b * e (f (g y)) :=
  ⟨mix hx hy ha hb hab, test _ (seq _ hf _ hg) _ he, by simp [smul_eq_mul]⟩

variable {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V}
section Project
open FromAxioms.Laboratory FromAxioms.Symmetries FromAxioms.BitCoords
open FromAxioms.PairTables FromAxioms.Reconstruction
variable (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S)
  (h1 : FiniteShape S)
  (cont : ∀ v, Continuous fun g => ρ g v) (stable : ∀ g, ρ g '' S ⊆ S)
  (h4 : PurePaths ρ S) (h5 : Laboratory.ExactBitTests L C) (one : Single L C)
  (faces : ∀ m, 1 ≤ m → ProperFace (F m) (F (m+1)))
  (same : PairFaceIsBit C (Laboratory.pair L)) (action : PairAction C (Laboratory.pair L) H)
  (locality : LocalChanges C (Laboratory.pair L) h1.2 action ρ)

local notation "M₀" => counted L C h1 (chart_mix C) cont stable h4 h5 one faces same action locality

/-- Laboratory version. The base hypothesis is automatic for observed
systems. This exposes all the existing stronger laboratory assumptions,
including exact bit tests. -/
theorem from_exact_data (D : Dynamics L) (rem : TestExtension.Subspaces (observed D))
    (extend : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      SwapCnot.Extends ((M₀).states K) (linearMaps ((M₀).changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      QuantumLinks.PairPaths ((M₀).states K) ((M₀).changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K → MeasurementMixtures.Wiring M₀ (observed D) K)
    (idle : SourceNode.A13 (M₀).tables (observed D)) :
    Module.finrank ℝ V = 3 ∧ ∀ N, 1 ≤ N → Reconstructed (observed D) N :=
  TestExtension.reconstruct (observed D) M₀ rem (fun N _ => ⟨(L.tests N).weight,rfl⟩)
    extend paths wire idle


/-- This is a separate condition on available tests. A12 only promises
arbitrarily accurate approximants to an admissible rule. -/
def TestLimits {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W) : Prop :=
  ∀ e : Module.Dual ℝ W, Set.MapsTo e O.states (Set.Icc 0 1) →
    (∀ ε : ℝ, 0 < ε → ∃ f ∈ O.effects, ∀ x ∈ O.states, |f x - e x| < ε) →
      e ∈ O.effects

def Calibrated (L : Labs T) (C : WeightedChart (F 2) S) : Prop :=
  ∀ x ∈ Apart.base (L.tests 2).weight, (C.coords x).1 = 1

omit [FiniteDimensional ℝ V] in
theorem exact_of_limits (D : Dynamics L) (approx : SourceNode.A12 (observed D 2))
    (closed : TestLimits (observed D 2)) (cal : Calibrated T L C) :
    Laboratory.ExactBitTests L C := by
  intro e he
  have valid : Set.MapsTo (homog C e) (observed D 2).states (Set.Icc 0 1) := by
    intro x hx
    obtain ⟨t,_,a,ha,eq⟩ := C.image.subset ⟨x,hx.1,rfl⟩
    have hw := cal x hx
    rw [eq] at hw
    change t * 1 = 1 at hw
    rw [mul_one] at hw
    rw [hw,one_smul] at eq
    rw [homog_unit C e eq]
    exact he a ha
  exact closed _ valid (approx _ valid)

def OneSector {I : Type*} (S : Set V) (sector : V → I) : Prop :=
  ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, sector x = sector y

/-- A path in the image needs a reachable representative in the chosen
group presentation. This is automatic for the image presentation. -/
def LiftPaths (ρ : G →* (V →L[ℝ] V)) : Prop :=
  ∀ u : Set.range ρ, Joined (⟨1,⟨1,map_one ρ⟩⟩ : Set.range ρ) u →
    ∃ g, Joined (1:G) g ∧ ρ g = u.val

omit [FiniteDimensional ℝ V] [IsTopologicalGroup G] [CompactSpace G] in
theorem paths_of_sector {I : Type*} (sector : V → I) (reach : SourceNode.A11 ρ S sector)
    (single : OneSector S sector) (lift : LiftPaths ρ) : PurePaths ρ S := by
  intro x hx y hy
  obtain ⟨u,hu,eq⟩ := reach x hx y hy (single x hx y hy)
  obtain ⟨g,hg,eg⟩ := lift u hu
  exact ⟨g,hg,by rw [eg]; exact eq⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem compact_controls (closed : SourceNode.A10 ρ)
    (bounded : Bornology.IsBounded (Set.range ρ)) : IsCompact (Set.range ρ) :=
  Metric.isCompact_of_isClosed_isBounded closed bounded

end Project

section SourceProof
open FromAxioms.Laboratory FromAxioms.Symmetries FromAxioms.BitCoords
open FromAxioms.PairTables FromAxioms.Reconstruction
variable (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S)
  (h1 : FiniteShape S)
  (cont : ∀ v, Continuous fun g => ρ g v) (stable : ∀ g, ρ g '' S ⊆ S)
  {I : Type*} (sector : V → I) (reach : SourceNode.A11 ρ S sector)
  (single : OneSector S sector) (lift : LiftPaths ρ)
  (D : Dynamics L) (approx : SourceNode.A12 (observed D 2))
  (closed : TestLimits (observed D 2)) (cal : Calibrated T L C)
  (one : Single L C)
  (faces : ∀ m, 1 ≤ m → ProperFace (F m) (F (m+1)))
  (same : PairFaceIsBit C (Laboratory.pair L)) (action : PairAction C (Laboratory.pair L) H)
  (locality : LocalChanges C (Laboratory.pair L) h1.2 action ρ)

local notation "M₀" => counted L C h1 (chart_mix C) cont stable
  (paths_of_sector sector reach single lift) (exact_of_limits T L C D approx closed cal)
  one faces same action locality

/-- Reconstruction from the operational predicates and the stated extra
laboratory hypotheses. The latter are obligations on a proposed model. -/
theorem quantum_theory (rem : TestExtension.Subspaces (observed D))
    (extend : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      SwapCnot.Extends ((M₀).states K) (linearMaps ((M₀).changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      QuantumLinks.PairPaths ((M₀).states K) ((M₀).changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K → MeasurementMixtures.Wiring M₀ (observed D) K)
    (idle : SourceNode.A13 (M₀).tables (observed D)) :
    Module.finrank ℝ V = 3 ∧ ∀ N, 1 ≤ N → Reconstructed (observed D) N :=
  from_exact_data T L C h1 cont stable (paths_of_sector sector reach single lift)
    (exact_of_limits T L C D approx closed cal) one faces same action locality D rem extend paths wire idle

end SourceProof
end
end FromAxioms.Reconstruction
