import FromAxioms.RegisterReadout

/-!
# Finite calibration for the register hypotheses H009–H019

At each width a basis can be selected from the product density matrices.
The same finite list works for weights, individual probabilities, complete
matrix charts and control comparisons. The last two comparisons need more
information than a single diagonal readout.
-/
namespace FromAxioms.RegisterProbes
noncomputable section
open Set StateCount ManyTables ManyBitPauli RegisterCalibration StateAutomorphisms
open Laboratory Reconstruction WeightedReachability
open scoped ComplexOrder

variable {F : ℕ → StateCount.System} {U : Tomography F} {L : Labs U} (D : Dynamics L)

/-- H009–H012 and H023 use the same bases, at every size. -/
theorem normalization (k : ℕ) :
    (observed D k).states = Apart.base (L.tests k).weight ∧
      Submodule.span ℝ (observed D k).states = ⊤ :=
  ⟨rfl,base_spans (L.tests k).weight⟩

theorem registers : ∀ n, 1 ≤ n →
    (observed D (size n)).states = Apart.base (L.tests (size n)).weight :=
  fun n _ => (normalization D (size n)).1

variable (T : Tables F) (b : Sites F) (n : ℕ)
local notation "E" => StateCount.System.Space (F (size n))
local notation "M" => Register (n+1)

def probes : Set E :=
  {x | ∃ a : Fin (n+1) → BitMat, (∀ i, a i ∈ densities (Fin 2)) ∧ matrix T b n x = piKron a}

/-- No assumption that all vectors in the span are physical. -/
theorem span : Submodule.span ℝ (probes T b n) = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  apply scalar_ext T b (n := n)
  intro a ha x hx
  exact (Submodule.mem_dualAnnihilator f).mp hf x (Submodule.subset_span ⟨a,ha,hx⟩)

def basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
  let B := Module.Basis.ofSpan (span T b n).ge
  B.reindex (B.indexEquiv (Module.finBasis ℝ E))

theorem product_input (i) : basis T b n i ∈ probes T b n := by
  unfold basis
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset (span T b n).ge (mem_range_self _)

theorem trace_one (i) : (matrix T b n (basis T b n i)).trace = 1 := by
  obtain ⟨a,ha,eq⟩ := product_input T b n i
  rw [eq,piKron_trace]
  exact Finset.prod_eq_one fun k _ => (ha k).2

/-- If each single-site density is a local preparation, the product
basis is in the actual preparation cone by the independent-input rule. -/
theorem physical (localStates : ∀ k, ∀ a ∈ densities (Fin 2),
    ∃ y ∈ (F 2).cone, (b k y).val = a) (i) : basis T b n i ∈ (F (size n)).cone := by
  obtain ⟨a,ha,eq⟩ := product_input T b n i
  choose y hy read using fun k => localStates k.val (a k) (ha k)
  obtain ⟨x,hx,h⟩ := ManyTables.product T b y hy
  simp only [read] at h
  rwa [matrix_injective T b n (eq.trans h.symm)]

/-- H018 and H019 for any real linear output space. -/
theorem on_basis {W : Type*} [AddCommGroup W] [Module ℝ W] (f g : E →ₗ[ℝ] W) :
    (Products T b (n := n) fun x => f x = g x) ↔
      ∀ i, f (basis T b n i) = g (basis T b n i) := by
  constructor
  · intro h i
    obtain ⟨a,ha,eq⟩ := product_input T b n i
    exact h a ha _ eq
  · intro h
    rw [(basis T b n).ext h]
    exact fun _ _ _ _ => rfl

/-- H013 and H015 reduce to normalization of finitely many products. -/
theorem weight_iff (w : Apart.Weight (F (size n))) :
    (Products T b (n := n) fun x => w.total x = (matrix T b n x).trace.re) ↔
      ∀ i, w.total (basis T b n i) = 1 := by
  change (Products T b (n := n) fun x => w.total x = weight T b n x) ↔ _
  rw [on_basis]
  apply forall_congr'
  intro i
  change (w.total _ = (matrix T b n (basis T b n i)).trace.re) ↔ _
  rw [trace_one,Complex.one_re]

/-- H014 and H016 follow from Hermiticity and just the real
Pauli correlations on the finite input basis. -/
theorem correlations (C : E →ₗ[ℝ] M)
    (hermitian : ∀ i, (C (basis T b n i)).IsHermitian)
    (agree : ∀ i s, (C (basis T b n i) * pauliString s).trace.re =
      (matrix T b n (basis T b n i) * pauliString s).trace.re) :
    Products T b (n := n) fun x => C x = matrix T b n x := by
  apply (on_basis T b n C (matrix T b n)).mpr
  intro i
  exact (expand_hermitian (hermitian i)).trans ((congrArg decode (funext (agree i))).trans
    (expand_hermitian (matrix_hermitian T b _)).symm)

/-- H017 uses only actual laboratory tests to compare outputs. -/
theorem routing (f g : Module.End ℝ E)
    (agree : ∀ i, ∀ e ∈ (observed D (size n)).effects,
      e (f (basis T b n i)) = e (g (basis T b n i))) :
    Products T b (n := n) fun x => matrix T b n (f x) = matrix T b n (g x) := by
  have h : f = g := (basis T b n).ext fun i =>
    Postselection.recognized (L.tests (size n)) (agree i)
  rw [h]
  exact fun _ _ _ _ => rfl

/-- The readout and weight used for reconstruction need no off-diagonal
matrix calibration. Compare only probabilities on this same finite list. -/
theorem readout (C : E →ₗ[ℝ] M)
    (record : SourceNode.A6 (observed D (size n)) C)
    (prepared : ∀ i, basis T b n i ∈ (observed D (size n)).states)
    (agree : ∀ i j, (C (basis T b n i) j j).re =
      (matrix T b n (basis T b n i) j j).re) :
    (observed D (size n)).states = preparations T b n ∧
      SourceNode.A6 (observed D (size n)) (matrix T b n) := by
  refine ⟨preparations_eq T b _ (L.tests (size n)).weight rfl
    ((weight_iff T b n _).mpr fun i => (prepared i).2),RegisterReadout.read T b _ C record ?_⟩
  intro a ha x hx j
  exact (on_basis T b n (RegisterReadout.output C j)
    (RegisterReadout.output (matrix T b n) j)).mpr (fun i => agree i j) a ha x hx


/-- Supply the entire equipment field using a finite set of measured
probabilities for each width. -/
theorem equipment (G : PairFromModel.Changes) (J : PairWigner.Chart)
    (C : ∀ k, (F (size k)).Space →ₗ[ℝ] Register (k+1))
    (prepared : ∀ k, 1 ≤ k → ∀ i, basis T b k i ∈ (observed D (size k)).states)
    (agree : ∀ k, 1 ≤ k → ∀ i j, (C k (basis T b k i) j j).re =
      (matrix T b k (basis T b k i) j j).re)
    (a3 : ∀ k, 1 ≤ k → SourceNode.A3 (observed D (size k)))
    (a6 : ∀ k, 1 ≤ k → SourceNode.A6 (observed D (size k)) (C k))
    (a14 : SourceNode.A14 T (observed D) b G J) :
    MeasurementMixtures.Equipment T b G J (observed D) where
  states k hk := (readout D T b k _ (a6 k hk) (prepared k hk) (agree k hk)).1
  read k hk := (readout D T b k _ (a6 k hk) (prepared k hk) (agree k hk)).2
  before := a3
  pair := a14

end
end FromAxioms.RegisterProbes
