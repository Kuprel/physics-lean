import FromAxioms.QuantumExample

/-!
# What connects the reversible changes at different sizes?

On exactly the same complex cones, retain all effects and every unitary
path. At one size allow all linear symmetries of the normalized states,
including transpose. Enlarging the smaller group defeats extension.
Enlarging the larger group defeats restriction. In each case the opposite
clause still holds for the very same embedding.
-/
namespace FromAxioms.RegisterLocality
open Matrix QuantumOperations QuantumCone ModelOperations LevelFace SelectedLevels
open StateAutomorphisms UnitaryActions KadisonWigner Universal
open PairWigner PairGates PairGroup ManyTables ManyBitPauli RegisterModel TableLocality
open QuantumPairExample QuantumExample QubitFromModel
open scoped ComplexOrder
noncomputable section

variable {N k : ℕ}

def symmetries (N : ℕ) : Submonoid (Module.End ℝ (Space N)) where
  carrier := {g | ⇑g '' (family N).states = (family N).states}
  one_mem' := Set.image_id _
  mul_mem' := by
    intro f g hf hg
    change (⇑f ∘ ⇑g) '' (family N).states = _
    rw [Set.image_comp,hg,hf]

def broad (N : ℕ) : Operations (Space N) where
  states := (family N).states
  changes := symmetries N
  effects := (family N).effects
  onto := fun _ h => h
  valid := (family N).valid

theorem includes_unitaries (N : ℕ) : (family N).changes ≤ (broad N).changes :=
  fun g hg => (family N).onto g hg

def flip (N : ℕ) : Module.End ℝ (Space N) where
  toFun x := ⟨x.valᵀ,hermitian_mem_span ((mem_span_iff _).mp x.property).transpose⟩
  map_add' := fun _ _ => Subtype.ext (transpose_add _ _)
  map_smul' := fun _ _ => Subtype.ext (transpose_smul _ _)

theorem flip_onto (N : ℕ) : ⇑(flip N) '' (family N).states = (family N).states := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact trans_mem hy
  · intro hx
    exact ⟨flip N x,trans_mem hx,Subtype.ext (transpose_transpose x.val)⟩

theorem flip_mem (N : ℕ) : flip N ∈ (broad N).changes := flip_onto N

theorem transpose_not_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) :
    ¬ ∀ A ∈ densities ι, conjN U A = Aᵀ := by
  intro h
  apply conj_ne_conj_transpose (V := 1) hu (by simp)
  intro A ha
  rw [one_mul,conjTranspose_one,mul_one]
  change conjN U A = _
  obtain ⟨v,p,hv,rfl⟩ := spectral ha
  simp only [map_sum,map_smul,transpose_sum,transpose_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (p i • ·) (h _ (ketbra_mem
    (show star (v i) ⬝ᵥ v i = 1 by rw [hv,if_pos rfl])))

theorem no_flip [Nontrivial (Fin k)] {g} (hg : g ∈ (family k).changes) :
    ¬ ∀ x ∈ (family k).states, g x = flip k x := by
  intro h
  obtain ⟨U,hu,rfl⟩ := hg
  apply transpose_not_unitary hu
  intro A ha
  exact congrArg Subtype.val (h ⟨A,hermitian_mem_span ha.1.isHermitian⟩ ha)

section
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def Extends (O : Operations V) (R : Operations W) (j : V →ₗ[ℝ] W) : Prop :=
  ∀ g ∈ O.changes, ∃ f ∈ R.changes, ∀ x ∈ O.states, f (j x) = j (g x)

def Restricts (O : Operations V) (R : Operations W) (j : V →ₗ[ℝ] W) : Prop :=
  ∀ f ∈ R.changes, ⇑f '' (⇑j '' O.states) = ⇑j '' O.states →
    ∃ g ∈ O.changes, ∀ x ∈ O.states, f (j x) = j (g x)

theorem face_onto {O : Operations V} {j : V →ₗ[ℝ] W} {f : Module.End ℝ W}
    {g : Module.End ℝ V} (hg : ⇑g '' O.states = O.states)
    (he : ∀ x ∈ O.states, f (j x) = j (g x)) :
    ⇑f '' (⇑j '' O.states) = ⇑j '' O.states := by
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨g x,hg.subset ⟨x,hx,rfl⟩,(he x hx).symm⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hg.symm.subset hx
    exact ⟨_,⟨z,hz,rfl⟩,he z hz⟩

end

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem independent_faces [Nontrivial (Fin k)] (d : ι ≃ Fin N) (e : Fin k ↪ ι) :
    ∃ j : Space k →ₗ[ℝ] Space N,
      LevelIdentification (family k) (family N) (chart d) e j ∧
      Restricts (broad k) (family N) j ∧ ¬ Extends (broad k) (family N) j ∧
      Extends (family k) (broad N) j ∧ ¬ Restricts (family k) (broad N) j := by
  obtain ⟨j,he,h⟩ := QuantumFaces.face_with_chart d e
  have hflip (x : Space k) (_ : x ∈ (family k).states) : flip N (j x) = j (flip k x) := by
    apply chart_inj d
    change (chart d (j x))ᵀ = _
    rw [he,pad_transpose,he]; rfl
  have impossible (g) (hg : g ∈ (family k).changes)
      (he' : ∀ x ∈ (family k).states, j (flip k x) = j (g x)) : False :=
    no_flip hg fun x hx =>
      h.faithful (moves _ hg hx) (moves (broad k) (flip_mem k) hx) (he' x hx).symm
  refine ⟨j,h,?_,?_,?_,?_⟩
  · intro f hf hface
    obtain ⟨g,hg,he'⟩ := h.restrict f hf hface
    exact ⟨g,includes_unitaries _ hg,he'⟩
  · intro hE
    obtain ⟨f,hf,hf'⟩ := hE _ (flip_mem k)
    obtain ⟨g,hg,hg'⟩ := h.restrict f hf (face_onto (O := family k) (flip_onto k) hf')
    exact impossible g hg (fun x hx => (hf' _ hx).symm.trans (hg' _ hx))
  · intro g hg
    obtain ⟨f,hf,hf'⟩ := h.extend g hg
    exact ⟨f,includes_unitaries _ hf,hf'⟩
  · intro hR
    obtain ⟨g,hg,hg'⟩ := hR _ (flip_mem N) (face_onto (O := family k) (flip_onto k) hflip)
    exact impossible g hg (fun x hx => (hflip _ hx).symm.trans (hg' _ hx))

/-- The register restriction follows from the restriction clause on a
selected four-level face when its coordinates and changes describe the
given pair. There is no separate group classification of the register
in this argument. -/
theorem restriction_of_face {F : ℕ → StateCount.System} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {O : Operations V} {R : Operations (F (size n)).Space}
    {L : V →ₗ[ℝ] Mat} {C : (F (size n)).Space →ₗ[ℝ] Register (n+1)}
    {e : Index ↪ Bits (n+1)} {j : V →ₗ[ℝ] (F (size n)).Space}
    {D : PairFromModel.Changes} {J : Chart}
    (hi : Function.Injective C) (hs : ⇑L '' O.states = densities Index)
    (hj : Set.MapsTo j O.states R.states)
    (he : ∀ x ∈ O.states, C (j x) = padN e (L x))
    (hd : ∀ g ∈ O.changes, ∃ T ∈ D, ∀ x ∈ O.states, T (point J (L x)) = point J (L (g x)))
    (hr : Restricts O R j) : Restriction R C e D J := by
  intro f hf g hg h
  have hm (x) (hx : x ∈ O.states) : C (f (j x)) = padN e (g (L x)) :=
    h _ (hs.subset ⟨x,hx,rfl⟩) _ (hj hx) (he _ hx)
  have hface : ⇑f '' (⇑j '' O.states) = ⇑j '' O.states := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      obtain ⟨y,hy,hy'⟩ := hs.symm.subset (hg.subset ⟨_,hs.subset ⟨x,hx,rfl⟩,rfl⟩)
      exact ⟨y,hy,hi (by rw [he _ hy,hy',hm _ hx])⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨A,ha,ha'⟩ := hg.symm.subset (hs.subset ⟨x,hx,rfl⟩)
      obtain ⟨y,hy,rfl⟩ := hs.symm.subset ha
      exact ⟨_,⟨y,hy,rfl⟩,hi (by rw [hm _ hy,ha',he _ hx])⟩
  obtain ⟨u,hu,hu'⟩ := hr f hf hface
  obtain ⟨T,hT,hT'⟩ := hd u hu
  refine ⟨T,hT,fun A ha => ?_⟩
  obtain ⟨x,hx,rfl⟩ := hs.symm.subset ha
  have eq := hm x hx
  rw [hu' _ hx,he _ (moves _ hu hx)] at eq
  rw [hT' _ hx,pad_injective e eq]

open QuantumSystems

/-- All other clauses of ConsistentTables hold even if global transpose
is admitted. It acts as transpose on every selected pair face. -/
theorem restriction_independent (n : ℕ) (hn : 1 ≤ n) :
    let O := broad (size n)
    let C := matrix model.tables sites n
    O.states = preparations model.tables sites n ∧
    (∀ x ∈ O.states, 0 ≤ (C x 0 0).re) ∧
    CompatibleCharts model.tables sites n pairChanges standard O.changes ∧
    Processing O C ∧ ¬ ∃ e, Restriction O C e pairChanges standard := by
  have hc := consistent n hn
  refine ⟨hc.normalized,hc.nonneg,?_,?_,?_⟩
  · intro i j h R hr
    obtain ⟨g,hg,he⟩ := hc.localPair i j h R hr
    exact ⟨g,includes_unitaries _ hg,he⟩
  · intro g hg p hp
    obtain ⟨a,ha,he⟩ := hc.processing 1 (family _).changes.one_mem p hp
    exact ⟨a ∘ₗ g,fun x hx => (family _).valid _ ha (moves (broad _) hg hx),
      fun x hx => he _ (moves (broad _) hg hx)⟩
  rintro ⟨e,hr⟩
  obtain ⟨T,hT,ht⟩ := hr _ (flip_mem _) (fun A => Aᵀ) transpose_densities (by
    intro A _ x _ hx
    rw [numbered] at hx ⊢
    change (chart (number n) x)ᵀ = _
    rw [hx,pad_transpose])
  obtain ⟨U,hu,hU⟩ := exact_pair.2 T hT
  exact transpose_not_unitary hu fun A ha =>
    point_inj (conj_mem hu ha) (trans_mem ha) ((hU A ha).symm.trans (ht A ha))

/-- A different test of locality. Keep the quantum states and effects
and allow precisely the unitaries fixing the all-zero preparation.
This example deliberately lacks full pure-state reachability. -/
def fixed (n : ℕ) : Operations (Space (size n)) where
  states := (family (size n)).states
  effects := (family (size n)).effects
  changes := {
    carrier := {g | g ∈ (family (size n)).changes ∧ ∀ x,
      matrix model.tables sites n x = basisP 0 → g x = x}
    one_mem' := ⟨(family _).changes.one_mem,fun _ _ => rfl⟩
    mul_mem' := by
      rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
      refine ⟨(family _).changes.mul_mem hf hg,fun x hx => ?_⟩
      change f (g x) = x
      rw [hg' _ hx,hf' _ hx] }
  onto := fun g hg => (family _).onto g hg.1
  valid := (family _).valid

theorem locality_independent (n : ℕ) (hn : 1 ≤ n) :
    let O := fixed n
    let C := matrix model.tables sites n
    O.states = preparations model.tables sites n ∧
    (∀ x ∈ O.states, 0 ≤ (C x 0 0).re) ∧
    (∃ e, Restriction O C e pairChanges standard) ∧
    Processing O C ∧ ¬ CompatibleCharts model.tables sites n pairChanges standard O.changes := by
  have hc := consistent n hn
  obtain ⟨e,he⟩ := hc.restriction
  have hr : Restriction (fixed n) (matrix model.tables sites n) e pairChanges standard :=
    fun f hf => he f hf.1
  have hp : Processing (fixed n) (matrix model.tables sites n) :=
    fun g hg => hc.processing g hg.1
  refine ⟨hc.normalized,hc.nonneg,⟨e,hr⟩,hp,fun hl => ?_⟩
  have hi := register (O := fixed n) hn (zero_site coordinates.ball aligned) exact_pair
    ⟨hc.normalized,hc.nonneg,hl,⟨e,hr⟩,hp⟩
  let u : Bits (n+1) := fun _ => 1
  have hne : (0 : Bits (n+1)) ≠ u := fun h => zero_ne_one (congrFun h 0 : (0 : Fin 2) = 1)
  have h0 : basisP (0 : Bits (n+1)) ∈ densities _ := ketbra_mem (by simp)
  obtain ⟨x,hx,hx'⟩ := hi.states.surjOn h0
  obtain ⟨U,hu,hu'⟩ := ManyBits.rotate (0 : Bits (n+1)) (Pi.single u 1) (by simp)
  obtain ⟨g,hg,hg'⟩ := hi.gate U hu
  have eq := hg' _ hx
  rw [hg.2 _ hx',hx',hu'] at eq
  have hh := congrArg (fun A : Register (n+1) => A 0 0) eq
  simp [basisP,ketbra_apply,hne] at hh

end
end FromAxioms.RegisterLocality
