import FromAxioms.SourceReconstruction

/-!
# Reversible devices and omitted outcomes in finite experiments

The pair group is built from the actual physical devices. Weight
preservation follows from the normalized pair table, and composition
of the two one-site extensions gives the required local action.
-/
namespace FromAxioms
noncomputable section
open Set StateCount Laboratory Reconstruction PairTables QuantumTheory
open ModelOperations ManyTables SourceNode

variable {F : ℕ → System} {G : Type*} [Group G]

namespace SourceNode
/-- A2 requires the inverse device as well as sequential composition. -/
def A2.inverse {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V) : Prop :=
  ∀ f ∈ O.changes, ∃ g ∈ O.changes, f * g = 1 ∧ g * f = 1

/-- A10 is imposed on the centered action of the available devices.
Every action is implemented and every bit device is included. -/
def A10.actual (m : Measurements F) (ρ : G →* (m.Space →L[ℝ] m.Space)) : Prop :=
  A10 ρ ∧ ∀ f, f ∈ (observed m.D 2).changes ↔
    ∃ g, liftChange m.reduction.chart m.reduction.shape.2 ρ g = f

/-- A13 starts with a single bit, and either port can be idle. -/
def A13.sites (T : Tables F) (O : Family F) : Prop :=
  (∀ n, Spectator.Idle T n (O (size n)) (O (size (n+1)))) ∧
    LocalTableActions.RightIdle T O

/-- A18 also applies to a face obtained by two successive omissions.
The physical device must preserve the final face but may move the
intermediate one. Both inclusion maps admit the extensions in A17. -/
def A18.nested (O : Family F) : Prop :=
  ∀ n, 1 ≤ n →
  ∀ (p : Module.Dual ℝ (F (n+2)).Space) (j : (F (n+1)).Space →ₗ[ℝ] (F (n+2)).Space),
    A15 (O (n+1)) (O (n+2)) p j → A17 (O (n+1)) (O (n+2)) j →
    ∀ (q : Module.Dual ℝ (F (n+1)).Space) (i : (F n).Space →ₗ[ℝ] (F (n+1)).Space),
      A15 (O n) (O (n+1)) q i → A17 (O n) (O (n+1)) i → A18 (O n) (O (n+2)) (j ∘ₗ i)
end SourceNode

namespace FiniteControls

variable (m : Measurements F)
local notation "C" => m.reduction.chart
local notation "O" => observed m.D
local notation "V" => StateCount.System.Space (F 4)
local notation "H" => (ModelOperations.Operations.changes (O 4))ˣ

/-- The available bit operators preserve the measured image because
they act on actual preparations. -/
theorem stable (ρ : G →* (m.Space →L[ℝ] m.Space)) (a10 : A10.actual m ρ) (g : G) :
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

variable (a12 : A12 (observed m.D 2)) (records : JointOutcomes.Available m.D)

def pair : PairAction C (Laboratory.pair m.L) H where
  act := action m
  cone := cone m
  weight := by
    have h := CalibratedPair.total m.D _ (JointOutcomes.pair m.D records (m.bit a12))
      C m.calibrated (PairRecords.products m.D _ _
        (JointOutcomes.pair_matches m.D records (m.bit a12)))
    rw [← h]
    exact conserved m

theorem realized (a2 : A2.inverse (O 4)) :
    PairOperators.Realizes m.D C (pair m a12 records) := by
  intro f
  constructor
  · intro hf
    obtain ⟨g,hg,hfg,hgf⟩ := a2 _ hf
    exact ⟨⟨⟨f,hf⟩,⟨g,hg⟩,Subtype.ext hfg,Subtype.ext hgf⟩,fun _ => rfl⟩
  · rintro ⟨g,eq⟩
    have same : g.val.val = f := LinearMap.ext eq
    exact same ▸ g.val.property

/-- Assemble the measured bit and pair apparatus directly from the
numbered clauses for the same family. -/
def apparatus {I : Type*} (ρ : G →* (m.Space →L[ℝ] m.Space)) (label : m.Space → I)
    (a2 : A2.inverse (O 4)) (a3 : ∀ n, 1 ≤ n → A3 (O n))
    (a10 : A10.actual m ρ) (a11 : A11 ρ m.reduction.states label)
    (a13 : A13.sites (tables m.L) O) (rem : TestExtension.Subspaces O)
    (a18 : A18.nested O) : Apparatus F I G H where
  m := m
  ρ := ρ
  stable := stable m ρ a10
  a10 := a10.1
  label := label
  a11 := a11
  a12 := a12
  rem := rem
  outcomes := records
  action := pair m a12 records
  first := a13.1 0
  right := a13.2
  bitControl g := (a10.2 _).mpr ⟨g,rfl⟩
  physical := realized m a12 records a2
  restrict := a18 2 (by decide)
  a3 n _ := a3 _ (Nat.one_le_pow _ _ (by decide))
  idle n _ := a13.1 n

end FiniteControls
end
end FromAxioms
