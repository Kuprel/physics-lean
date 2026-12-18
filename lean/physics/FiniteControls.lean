import physics.SourceReconstruction

namespace Theory
noncomputable section
open Set StateCount Laboratory Reconstruction PairTables QuantumTheory
open ModelOperations ManyTables Axioms

variable {F : ℕ → System} {G : Type*} [Group G]

namespace Axioms

/-- ClosedControls is imposed on the centered action of the available devices.
Every action is implemented and every bit device is included. -/
def ClosedControls.actual (m : Measurements F) (ρ : G →* (m.Space →L[ℝ] m.Space)) : Prop :=
  ClosedControls ρ ∧ ∀ f, f ∈ (observed m.D 2).changes ↔
    ∃ g, liftChange m.reduction.chart m.reduction.shape.2 ρ g = f
end Axioms

namespace FiniteControls

variable (m : Measurements F)
local notation "C" => m.reduction.chart
local notation "O" => observed m.D
local notation "V" => StateCount.System.Space (F 4)
local notation "H" => (ModelOperations.Operations.changes (O 4))ˣ

/-- The available bit operators preserve the measured image because
they act on actual preparations. -/
theorem stable (ρ : G →* (m.Space →L[ℝ] m.Space)) (a10 : ClosedControls.actual m ρ) (g : G) :
    ρ g '' m.reduction.states ⊆ m.reduction.states := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨x,hx,eq⟩ := m.reduction.image.symm.subset (mem_image_of_mem _ hv)
  let B := bitEquiv C m.reduction.shape.2
  let f := liftChange C m.reduction.shape.2 ρ g
  have allowed : f ∈ (O 2).changes := (a10.2 _).mpr ⟨g,rfl⟩
  have read : (C).coords (f x) = (1,ρ g v) := by
    change B (B.symm (LinearMap.prodMap LinearMap.id (ρ g).toLinearMap ((C).coords x))) = _
    rw [B.apply_symm_apply,eq]
    rfl
  obtain ⟨w,hw,ew⟩ := m.reduction.image.subset ⟨_,moves _ allowed hx,read⟩
  have same : w = ρ g v := congrArg Prod.snd ew
  rw [← same]
  exact hw

def action : H →* (V ≃ₗ[ℝ] V) where
  toFun g := LinearEquiv.ofLinearMap g.val.val g.inv.val
    (congrArg Subtype.val g.val_inv) (congrArg Subtype.val g.inv_val)
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

theorem conserved (g : H) (x : V) : (m.L.tests 4).total (action m g x) = (m.L.tests 4).total x :=
  LinearMap.congr_fun (show (m.L.tests 4).total.comp (action m g).toLinearMap =
    (m.L.tests 4).total from LinearMap.ext_on (WeightedReachability.base_spans
      (m.L.tests 4).weight) fun _ hx => (moves (O 4) g.val.property hx).2.trans hx.2.symm) x

theorem cone (g : H) : MapsTo (action m g) (F 4).cone (F 4).cone := by
  intro x hx
  by_cases zero : x = 0
  · rw [zero,map_zero]
    exact zero ▸ hx
  obtain ⟨y,hy,h⟩ := Apart.normalize (m.L.tests 4).weight hx zero
  rw [h,map_smul]
  exact (F 4).scale (moves (O 4) g.val.property hy).1 _
    ((m.L.tests 4).weight.pos _ hx zero).le

variable (a6 : BitCompleteness (observed m.D 2)) (records : JointOutcomes.Available m.D)

def pair : PairAction C (Laboratory.pair m.L) H where
  act := action m
  cone := cone m
  weight := by
    have h := CalibratedPair.total m.D _ (JointOutcomes.pair m.D records (m.bit a6))
      C m.calibrated (PairRecords.products m.D _ _
        (JointOutcomes.pair_matches m.D records (m.bit a6)))
    rw [← h]
    exact conserved m

theorem realized (invertible : ModelOperations.Reversible (O 4)) :
    PairOperators.Realizes m.D C (pair m a6 records) := by
  intro f
  constructor
  · intro hf
    obtain ⟨g,hg,hfg,hgf⟩ := invertible _ hf
    exact ⟨⟨⟨f,hf⟩,⟨g,hg⟩,Subtype.ext hfg,Subtype.ext hgf⟩,fun _ => rfl⟩
  · rintro ⟨g,eq⟩
    have same : g.val.val = f := LinearMap.ext eq
    exact same ▸ g.val.property

/-- Assemble the measured bit and pair apparatus directly from the
numbered clauses for the same family. -/
def apparatus (ρ : G →* (m.Space →L[ℝ] m.Space))
    (invertible : ModelOperations.Reversible (O 4)) (a2 : ∀ n, 1 ≤ n → A2 (O (ManyTables.size n)))
    (a10 : ClosedControls.actual m ρ) (a11 : PureTransport ρ m.reduction.states)
    (a12 : IdleExtensions (tables m.L) O) (rem : TestExtension.Subspaces O)
    (a17 : A21.finite O) : Apparatus F G H where
  m := m
  ρ := ρ
  stable := stable m ρ a10
  a10 := a10.1
  a11 := a11
  a6 := a6
  rem := rem
  outcomes := records
  action := pair m a6 records
  bitControl g := (a10.2 _).mpr ⟨g,rfl⟩
  physical := realized m a6 records invertible
  restrict := A21.two_steps a17 2 (by decide)
  a2 := a2
  idle := a12
end FiniteControls
end
end Theory
