import math.FrameSymmetries
import math.FrameMarginals
import math.Stinespring

/-!
# Representations and marginals of probability processes

The arguments start with affine functions on lists and their extension
property. The Kraus operators, dilation and action on correlations are
conclusions. The reference need not be in a product state.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateAutomorphisms Composite QuantumChannels QuantumCode Choi Stinespring
open scoped Kronecker ComplexOrder

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {f : ListSpace ι → ListSpace κ} {Φ : Choi.Map ι κ}

theorem Agrees.decode_eq (h : Agrees f Φ) (hc : IsChannel Φ)
    {p : ListSpace ι} (hp : Law p) : decode κ (f p) = Φ (decode ι p) := by
  rw [h.on_laws hp,action,decode_table (channel_density hc (law_coordinates hp).1).1.isHermitian]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [Fintype α] in
theorem blocks_idle (h : IsChannel Φ) (Z : Matrix (α × ι) (α × ι) ℂ) :
    ptraceB (blocks α Φ Z) = ptraceB Z := by
  ext i j
  exact h.tp (Z.submatrix (Prod.mk i) (Prod.mk j))

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [Fintype ι] [Fintype κ] in
theorem blocks_active (Φ : Choi.Map ι κ) (Z : Matrix (α × ι) (α × ι) ℂ) :
    ptraceA (blocks α Φ Z) = Φ (ptraceA Z) := by
  have sum : ptraceA Z = ∑ i, Z.submatrix (Prod.mk i) (Prod.mk i) := by
    ext a b; rw [ptraceA_apply,Matrix.sum_apply]; rfl
  rw [sum,map_sum]
  ext a b; rw [ptraceA_apply,Matrix.sum_apply]; rfl

/-- The two marginal equalities hold for any allowed extension and
any joint input, including entangled ones. -/
theorem Process.local_action (h : Process f)
    {g : ListSpace (α × ι) → ListSpace (α × κ)} (hg : Extension f g)
    {p : ListSpace (α × ι)} (hp : Law p) :
    left (g p) = left p ∧ right (g p) = f (right p) := by
  obtain ⟨Φ,⟨hc,ha⟩,_⟩ := (channel_iff f).mp h
  obtain ⟨Ψ,hq,_,he⟩ := hg.1.linear
  have e := forced_blocks (fun _ hx => channel_density hc hx) ha hg hq he
  obtain ⟨hx,_⟩ := law_coordinates hp
  have d : decode _ (g p) = blocks α Φ (decode _ p) := by
    rw [he.on_laws hp,action,decode_table (hq _ hx).1.isHermitian,e]
  have hr : ptraceA (decode _ p) ∈ densities ι :=
    ⟨ptraceA_posSemidef hx.1,(ptraceA_trace _).trans hx.2⟩
  simp only [left,right,d,blocks_idle hc,blocks_active,ha _ hr,and_self]

/-- The sum uses at most input dimension times output dimension operators. -/
theorem kraus_iff (f : ListSpace ι → ListSpace κ) :
    Process f ↔ ∃ K : ι × κ → Matrix κ ι ℂ, (∑ i, (K i)ᴴ * K i) = 1 ∧
      ∀ p, Law p → f p = table _ (evolve K (decode _ p)) := by
  constructor
  · intro h
    obtain ⟨Φ,⟨hc,ha⟩,_⟩ := (channel_iff f).mp h
    obtain ⟨K,hk,eq⟩ := hc.kraus
    refine ⟨K,hk,fun p hp => ?_⟩
    rw [ha.on_laws hp,action,eq]
  · rintro ⟨K,hk,eq⟩
    have ha : Agrees f (operation K) := by
      intro X hx; rw [eq _ (table_law hx),decode_table hx.1.isHermitian]; rfl
    exact (channel_iff _).mpr ⟨_,⟨channel hk,ha⟩,
      fun _ a => agrees_unique (fun _ hx => channel_density a.1 hx) a.2
        (fun _ hx => channel_density (channel hk) hx) ha⟩

/-- An isometric representation stated directly on probability lists. -/
structure Represents (f : ListSpace ι → ListSpace κ) (V : Matrix (α × κ) ι ℂ) : Prop where
  isometry : Vᴴ * V = 1
  apply : ∀ p, Law p → f p = table _ (ptraceA (V * decode _ p * Vᴴ))

omit [DecidableEq α] in
theorem Represents.iff_dilation (hc : IsChannel Φ) (ha : Agrees f Φ)
    (V : Matrix (α × κ) ι ℂ) : Represents f V ↔ Dilates Φ V := by
  constructor
  · intro h
    have hk : (∑ i, (block V i)ᴴ * block V i) = 1 := by
      rw [← h.isometry]
      ext x y
      simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Fintype.sum_prod_type,block]; rfl
    have a : Agrees f (operation (block V)) := by
      intro X hx
      rw [h.apply _ (table_law hx),decode_table hx.1.isHermitian,Stinespring.reduce]
    have eq := agrees_unique (fun _ hx => channel_density hc hx) ha
      (fun _ hx => channel_density (channel hk) hx) a
    exact ⟨h.isometry,fun X => (Stinespring.reduce V X).trans (DFunLike.congr_fun eq.symm X)⟩
  · intro h
    refine ⟨h.isometry,fun p hp => ?_⟩
    rw [h.discard,ha.on_laws hp]; rfl

/-- Minimal environment size, including the lower bound on every
competing isometric representation. -/
theorem Process.dilation (h : Process f) :
    ∃ Φ : Choi.Map ι κ, IsChannel Φ ∧ Agrees f Φ ∧
      (∃ V : Matrix (Fin (Choi.matrix Φ).rank × κ) ι ℂ, Represents f V) ∧
      ∀ (β : Type) [Fintype β] [DecidableEq β] (W : Matrix (β × κ) ι ℂ),
        Represents f W → (Choi.matrix Φ).rank ≤ Fintype.card β := by
  obtain ⟨Φ,⟨hc,ha⟩,_⟩ := (channel_iff f).mp h
  obtain ⟨V,hv⟩ := Stinespring.minimal hc
  exact ⟨Φ,hc,ha,⟨V,(Represents.iff_dilation hc ha _).mpr hv⟩,fun _ _ _ _ hw =>
    Stinespring.dimension ((Represents.iff_dilation hc ha _).mp hw)⟩

theorem Process.dilation_unique (h : Process f) {V W : Matrix (α × κ) ι ℂ}
    (hv : Represents f V) (hw : Represents f W) :
    ∃ U : Matrix α α ℂ, U ∈ unitaryGroup α ℂ ∧ U ⊗ₖ (1 : Matrix κ κ ℂ) * V = W := by
  obtain ⟨_,⟨hc,ha⟩,_⟩ := (channel_iff f).mp h
  exact Stinespring.unique ((Represents.iff_dilation hc ha _).mp hv)
    ((Represents.iff_dilation hc ha _).mp hw)

/-- Relative entropy is understood in the extended reals, including
infinite values when the supports are incompatible. -/
def divergence (p q : ListSpace ι) :=
  RelativeEntropy.relativeEntropy (decode _ p) (decode _ q)

theorem Process.data_processing (h : Process f) {p q} (hp : Law p) (hq : Law q) :
    divergence (f p) (f q) ≤ divergence p q := by
  obtain ⟨_,⟨hc,ha⟩,_⟩ := (channel_iff f).mp h
  rw [divergence,divergence,ha.decode_eq hc hp,ha.decode_eq hc hq]
  exact QuantumChannels.data_processing hc (law_coordinates hp).1.1 (law_coordinates hq).1.1

end
end Theory.FrameTheory
