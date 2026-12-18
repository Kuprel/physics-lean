import math.FrameProducts

/-!
# From operations on probability lists to quantum channels

The operation is just a function. It takes laws to laws and respects
binary mixtures. To test extension, ask for a second such function on
a pair which acts as prescribed on independent laws. No matrix action
on correlated laws is specified. One copy of the input as a reference
suffices, and the extension is unique on all joint laws.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateAutomorphisms StateExtension QuantumChannels Choi
open scoped Kronecker ComplexOrder
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

/-- A map of convex sets. Values anywhere outside the set are immaterial. -/
structure AffineOnLaws (f : ListSpace ι → ListSpace κ) : Prop where
  maps : ∀ p, Law p → Law (f p)
  mix : ∀ p q, Law p → Law q → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • p + b • q) = a • f p + b • f q

/-- Agreement is tested only on product inputs. -/
def Extension (f : ListSpace ι → ListSpace κ)
    (g : ListSpace (α × ι) → ListSpace (α × κ)) : Prop :=
  AffineOnLaws g ∧ ∀ p q, Law p → Law q →
    g (independent p q) = independent p (f q)

def Process (f : ListSpace ι → ListSpace κ) : Prop :=
  AffineOnLaws f ∧ ∃ g : ListSpace (ι × ι) → ListSpace (ι × κ), Extension f g

def Agrees (f : ListSpace ι → ListSpace κ) (Φ : Choi.Map ι κ) : Prop :=
  ∀ X ∈ densities ι, f (table ι X) = table κ (Φ X)

def action (Φ : Choi.Map ι κ) (p : ListSpace ι) := table κ (Φ (decode ι p))

theorem action_agrees (Φ : Choi.Map ι κ) : Agrees (action Φ) Φ := by
  intro X hx
  rw [action,decode_table hx.1.isHermitian]

theorem Agrees.on_laws {f : ListSpace ι → ListSpace κ} {Φ : Choi.Map ι κ}
    (h : Agrees f Φ) {p : ListSpace ι} (hp : Law p) : f p = action Φ p := by
  obtain ⟨hx,he⟩ := law_coordinates hp
  exact (congrArg f he.symm).trans (h _ hx)

theorem channel_density {Φ : Choi.Map ι κ} (h : IsChannel Φ)
    {X : Matrix ι ι ℂ} (hx : X ∈ densities ι) : Φ X ∈ densities κ := by
  obtain ⟨K,_,he⟩ := h.kraus
  exact ⟨by rw [he]; exact evolve_pos _ hx.1,(h.tp _).trans hx.2⟩

/-- The matrix action is forced by its values on probability lists. -/
theorem agrees_unique {f : ListSpace ι → ListSpace κ} {Φ Ψ : Choi.Map ι κ}
    (hp : ∀ X ∈ densities ι, Φ X ∈ densities κ) (ap : Agrees f Φ)
    (hq : ∀ X ∈ densities ι, Ψ X ∈ densities κ) (aq : Agrees f Ψ) : Φ = Ψ := by
  apply LinearMap.ext
  intro A
  refine by_density (P := fun X => Φ X = Ψ X) (by simp) ?_ ?_ ?_ A
  · intro X Y hx hy; rw [map_add,map_add,hx,hy]
  · intro c X hx; rw [map_smul,map_smul,hx]
  · intro X hx
    exact table_injective (hp X hx).1.isHermitian (hq X hx).1.isHermitian
      ((ap X hx).symm.trans (aq X hx))

theorem AffineOnLaws.linear {f : ListSpace ι → ListSpace κ} (h : AffineOnLaws f) :
    ∃ Φ : Choi.Map ι κ, (∀ X ∈ densities ι, Φ X ∈ densities κ) ∧
      (∀ X, (Φ X).trace = X.trace) ∧ Agrees f Φ := by
  let g := fun X => decode κ (f (table ι X))
  have hm : Mixtures g := by
    refine ⟨fun X hx => (law_coordinates (h.maps _ (table_law hx))).1,?_⟩
    intro X Y hx hy a b ha hb hab
    simp only [g,map_add,map_smul,h.mix _ _ (table_law hx) (table_law hy) a b ha hb hab]
  obtain ⟨Φ,⟨he,ht,_⟩,_⟩ := StateExtension.extension hm
  refine ⟨Φ,fun X hx => ?_,ht,fun X hx => ?_⟩
  · rw [he _ hx]; exact hm.states X hx
  · rw [he _ hx]; exact (law_coordinates (h.maps _ (table_law hx))).2.symm

theorem affine_of_channel {f : ListSpace ι → ListSpace κ} {Φ : Choi.Map ι κ}
    (h : IsChannel Φ) (ha : Agrees f Φ) : AffineOnLaws f := by
  constructor
  · intro p hp
    rw [ha.on_laws hp]
    exact table_law (channel_density h (law_coordinates hp).1)
  · intro p q hp hq a b h1 h2 h3
    rw [ha.on_laws (convex ι hp hq h1 h2 h3),ha.on_laws hp,ha.on_laws hq]
    change table κ ((Φ.restrictScalars ℝ) (decode ι _)) =
      a • table κ ((Φ.restrictScalars ℝ) (decode ι p)) +
      b • table κ ((Φ.restrictScalars ℝ) (decode ι q))
    simp only [map_add,map_smul]

/-- Complex linearity of the block action. -/
def blocks (α : Type) (Φ : Choi.Map ι κ) : Choi.Map (α × ι) (α × κ) where
  toFun := amplify Φ
  map_add' := by
    intro X Y
    ext i j
    simp [amplify,Matrix.submatrix_add]
  map_smul' := by
    intro c X
    ext i j
    simp [amplify,Matrix.submatrix_smul]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [Fintype α] [Fintype ι] [Fintype κ] in
theorem blocks_product (Φ : Choi.Map ι κ) (A : Matrix α α ℂ) (B : Matrix ι ι ℂ) :
    blocks α Φ (A ⊗ₖ B) = A ⊗ₖ Φ B := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change Φ (A i j • B) a b = A i j * Φ B a b
  rw [map_smul,Matrix.smul_apply,smul_eq_mul]

omit [DecidableEq ι] [DecidableEq κ] in
theorem blocks_trace (α : Type) [Fintype α]
    {Φ : Choi.Map ι κ} (h : ∀ X, (Φ X).trace = X.trace)
    (Z : Matrix (α × ι) (α × ι) ℂ) : (blocks α Φ Z).trace = Z.trace := by
  simp only [trace,diag_apply,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => h (Z.submatrix (Prod.mk i) (Prod.mk i))

/-- Linearity and independent inputs leave no freedom on correlated
inputs, even without assuming complete positivity. -/
theorem forced_blocks {f : ListSpace ι → ListSpace κ} {Φ : Choi.Map ι κ}
    (hp : ∀ X ∈ densities ι, Φ X ∈ densities κ) (ha : Agrees f Φ)
    {g : ListSpace (α × ι) → ListSpace (α × κ)} (hg : Extension f g)
    {Ψ : Choi.Map (α × ι) (α × κ)}
    (hq : ∀ X ∈ densities (α × ι), Ψ X ∈ densities (α × κ)) (hb : Agrees g Ψ) :
    Ψ = blocks α Φ := by
  apply LinearMap.ext
  intro Z
  refine by_products (P := fun X => Ψ X = blocks α Φ X) (by simp) ?_ ?_ ?_ Z
  · intro X Y hx hy; rw [map_add,map_add,hx,hy]
  · intro c X hx; rw [map_smul,map_smul,hx]
  · intro A hA B hB
    have hAB := density_product hA hB
    rw [blocks_product]
    apply table_injective (hq _ hAB).1.isHermitian (density_product hA (hp B hB)).1.isHermitian
    rw [← hb _ hAB,← independent_table hA hB,hg.2 _ _ (table_law hA) (table_law hB),
      ha _ hB,independent_table hA (hp B hB)]

theorem extension_of_channel (α : Type) [Fintype α] [DecidableEq α]
    {f : ListSpace ι → ListSpace κ} {Φ : Choi.Map ι κ}
    (h : IsChannel Φ) (ha : Agrees f Φ) :
    Extension (α := α) f (action (blocks α Φ)) := by
  have preserves (Z) (hz : Z ∈ densities (α × ι)) : blocks α Φ Z ∈ densities (α × κ) :=
    ⟨h.cp α Z hz.1,(blocks_trace α h.tp Z).trans hz.2⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    exact table_law (preserves _ (law_coordinates hp).1)
  · intro p q _ _ a b _ _ _
    let L := (table (α × κ)).comp (((blocks α Φ).restrictScalars ℝ).comp (decode (α × ι)))
    change L (a • p + b • q) = a • L p + b • L q
    rw [map_add,map_smul,map_smul]
  · intro p q hp hq
    obtain ⟨A,⟨hA,rfl⟩,_⟩ := (frame_iff p).mp hp
    obtain ⟨B,⟨hB,rfl⟩,_⟩ := (frame_iff q).mp hq
    rw [independent_table hA hB,action_agrees _ _ (density_product hA hB),
      blocks_product,ha _ hB,independent_table hA (channel_density h hB)]

/-- This criterion is entirely in terms of the two convex sets and
independent lists. The channel and its complex linearity are conclusions. -/
theorem channel_iff (f : ListSpace ι → ListSpace κ) :
    Process f ↔ ∃! Φ : Choi.Map ι κ, IsChannel Φ ∧ Agrees f Φ := by
  constructor
  · rintro ⟨hf,g,hg⟩
    obtain ⟨Φ,hp,ht,ha⟩ := hf.linear
    obtain ⟨Ψ,hq,_,hb⟩ := hg.1.linear
    have eq := forced_blocks hp ha hg hq hb
    have idle : Idle Φ := by
      intro X hx
      rw [eq] at hq
      exact (hq X hx).1
    refine ⟨Φ,⟨⟨idle_iff.mp idle,ht⟩,ha⟩,?_⟩
    exact fun Ω hw => agrees_unique (fun _ hx => channel_density hw.1 hx) hw.2 hp ha
  · rintro ⟨Φ,⟨h,ha⟩,_⟩
    exact ⟨affine_of_channel h ha,_,extension_of_channel ι h ha⟩

/-- A single reference gives extensions to every size. Two extensions
agree on every joint law. -/
theorem all_references {f : ListSpace ι → ListSpace κ} (hf : Process f)
    (α : Type) [Fintype α] [DecidableEq α] :
    ∃ g : ListSpace (α × ι) → ListSpace (α × κ), Extension f g ∧
      ∀ g', Extension f g' → ∀ p, Law p → g' p = g p := by
  obtain ⟨Φ,⟨h,ha⟩,_⟩ := (channel_iff f).mp hf
  refine ⟨_,extension_of_channel α h ha,?_⟩
  intro g hg p hp
  obtain ⟨Ψ,hq,_,hb⟩ := hg.1.linear
  rw [hb.on_laws hp,forced_blocks (fun _ hx => channel_density h hx) ha hg hq hb]

end
end Theory.FrameTheory
