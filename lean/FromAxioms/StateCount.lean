import FromAxioms.AffineBit
import FromAxioms.Counting

namespace FromAxioms.StateCount

open Set Submodule
open scoped TensorProduct

noncomputable section

universe u

/-- Subnormalized and arbitrarily weighted preparations, with zero allowed.
We count their span, so unused ambient coordinates have no effect. -/
structure System where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module ℝ V]
  [fin : FiniteDimensional ℝ V]
  states : Set V
  zero : 0 ∈ states
  plus : ∀ {x y}, x ∈ states → y ∈ states → x + y ∈ states
  scale : ∀ {x}, x ∈ states → ∀ t : ℝ, 0 ≤ t → t • x ∈ states

attribute [instance] System.add System.mod System.fin

namespace System

abbrev Space (S : System) := ↥(Submodule.span ℝ S.states)

def cone (S : System) : Set S.Space := {x | x.val ∈ S.states}

def count (S : System) := Module.finrank ℝ S.Space

/-- Every vector of the state span is a difference of weighted preparations. -/
theorem difference (S : System) (x : S.Space) :
    ∃ a ∈ S.cone, ∃ b ∈ S.cone, x = a - b := by
  have aux : ∀ v ∈ Submodule.span ℝ S.states,
      ∃ a ∈ S.states, ∃ b ∈ S.states, v = a - b := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem a ha => exact ⟨a, ha, 0, S.zero, (sub_zero a).symm⟩
    | zero => exact ⟨0, S.zero, 0, S.zero, (sub_zero _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨c, hc, d, hd, rfl⟩ := hy
      exact ⟨_, S.plus ha hc, _, S.plus hb hd, by abel⟩
    | smul t x _ hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rcases le_total 0 t with ht|ht
      · exact ⟨_, S.scale ha t ht, _, S.scale hb t ht, smul_sub _ _ _⟩
      · exact ⟨_, S.scale hb (-t) (neg_nonneg.mpr ht),
          _, S.scale ha (-t) (neg_nonneg.mpr ht), by rw [smul_sub, neg_smul, neg_smul]; abel⟩
  obtain ⟨a, ha, b, hb, he⟩ := aux x.val x.property
  exact ⟨⟨a, subset_span ha⟩, ha, ⟨b, subset_span hb⟩, hb, Subtype.ext he⟩

theorem injective {W : Type*} [AddCommGroup W] [Module ℝ W] {S : System}
    (f : S.Space →ₗ[ℝ] W) (hf : InjOn f S.cone) : Function.Injective f := by
  intro x y h
  obtain ⟨a, ha, b, hb, e⟩ := S.difference (x - y)
  have hz := congrArg f e
  rw [map_sub, map_sub, h, sub_self, eq_comm, sub_eq_zero] at hz
  exact sub_eq_zero.mp (e.trans (sub_eq_zero.mpr (hf ha hb hz)))

end System

/-- Local statistics in independent coordinates. Tomography distinguishes
weighted preparations. Independent preparations realize every product table.
The joint table need not itself be a product. -/
structure LocalTables (A B P : System) where
  table : P.Space →ₗ[ℝ] A.Space ⊗[ℝ] B.Space
  separates : InjOn table P.cone
  prepare : ∀ a ∈ A.cone, ∀ b ∈ B.cone, ∃ z ∈ P.cone, table z = a ⊗ₜ[ℝ] b

/-- The product tables span the entire tensor product. Surjectivity here
concerns the linear span, not which tables are physical states. -/
theorem LocalTables.onto {A B P : System} (L : LocalTables A B P) :
    Function.Surjective L.table := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← TensorProduct.span_tmul_eq_top,
    Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  have mem (a) (ha : a ∈ A.cone) (b) (hb : b ∈ B.cone) :
      a ⊗ₜ[ℝ] b ∈ LinearMap.range L.table := by
    obtain ⟨z, _, hz⟩ := L.prepare a ha b hb
    exact ⟨z, hz⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := A.difference x
  obtain ⟨c, hc, d, hd, rfl⟩ := B.difference y
  rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub]
  exact sub_mem (sub_mem (mem a ha c hc) (mem a ha d hd))
    (sub_mem (mem b hb c hc) (mem b hb d hd))

theorem LocalTables.count_product {A B P : System} (L : LocalTables A B P) :
    P.count = A.count * B.count := by
  let e := LinearEquiv.ofBijective L.table ⟨System.injective L.table L.separates, L.onto⟩
  exact e.finrank_eq.trans Module.finrank_tensorProduct

/-- A3 for one extra outcome. The old states are identified with the zero
face of an effect which is positive on at least one new preparation. -/
structure ProperFace (A B : System) where
  embed : A.Space →ₗ[ℝ] B.Space
  faithful : InjOn embed A.cone
  effect : B.Space →ₗ[ℝ] ℝ
  nonneg : ∀ b ∈ B.cone, 0 ≤ effect b
  face : embed '' A.cone = {b ∈ B.cone | effect b = 0}
  possible : ∃ b ∈ B.cone, 0 < effect b

theorem ProperFace.count_lt {A B : System} (F : ProperFace A B) : A.count < B.count := by
  have hz (x) (hx : x ∈ A.cone) : F.effect (F.embed x) = 0 :=
    (F.face.subset (mem_image_of_mem _ hx)).2
  have hn : LinearMap.range F.embed ≠ ⊤ := by
    obtain ⟨b, _, hb⟩ := F.possible
    intro he
    obtain ⟨x, rfl⟩ := LinearMap.range_eq_top.mp he b
    obtain ⟨a, ha, c, hc, rfl⟩ := A.difference x
    rw [map_sub, map_sub, hz a ha, hz c hc, sub_self] at hb
    exact lt_irrefl _ hb
  unfold System.count
  rw [← LinearMap.finrank_range_of_inj (System.injective F.embed F.faithful)]
  exact Submodule.finrank_lt hn

/-- K(N) is the dimension of the span of all weighted preparations. -/
def K (F : ℕ → System) (n : ℕ) := (F n).count

theorem count_multiplies (F : ℕ → System)
    (h2 : ∀ a b, 1 ≤ a → 1 ≤ b → LocalTables (F a) (F b) (F (a * b))) :
    Counting.CountMultiplies (K F) :=
  fun a b ha hb => (h2 a b ha hb).count_product

theorem count_increases (F : ℕ → System)
    (h3 : ∀ n, 1 ≤ n → ProperFace (F n) (F (n + 1))) :
    Counting.CountIncreases (K F) := by
  intro a b ha hab
  induction b, hab using Nat.le_induction with
  | base => exact (h3 a ha).count_lt
  | succ b h ih => exact lt_trans ih (h3 b (by omega)).count_lt

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V}

/-- Record total weight as the first coordinate. A preparation of weight t
and normalized coordinates x has coordinates (t, t x). -/
structure WeightedChart (A : System) (S : Set V) where
  coords : A.Space →ₗ[ℝ] ℝ × V
  faithful : InjOn coords A.cone
  image : coords '' A.cone = {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ S, v = t • ((1 : ℝ), x)}

/-- Differences of normalized states span all directions at weight zero.
One normalized state then supplies the remaining coordinate. -/
theorem WeightedChart.onto {A : System} (C : WeightedChart A S)
    (hi : (interior S).Nonempty) : Function.Surjective C.coords := by
  have mem (x) (hx : x ∈ S) : ((1 : ℝ), x) ∈ LinearMap.range C.coords := by
    obtain ⟨a, _, ha⟩ := C.image.symm.subset
      (show ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ S, ((1 : ℝ), x) = t • ((1 : ℝ), y)
        from ⟨1, zero_le_one, x, hx, (one_smul _ _).symm⟩)
    exact ⟨a, ha⟩
  obtain ⟨p, hp⟩ := hi.mono interior_subset
  let L := LinearMap.range C.coords
  let D := L.comap (LinearMap.inr ℝ ℝ V)
  have hsub : Homeomorph.subRight p '' S ⊆ (D : Set V) := by
    rintro _ ⟨x, hx, rfl⟩
    change ((0 : ℝ), x - p) ∈ L
    simpa using L.sub_mem (mem x hx) (mem p hp)
  have ht : D = ⊤ := by
    apply D.eq_top_of_nonempty_interior'
    apply Nonempty.mono (interior_mono hsub)
    rw [← (Homeomorph.subRight p).image_interior]
    exact hi.image _
  rintro ⟨t, x⟩
  have hz : ((0 : ℝ), x - t • p) ∈ L := show x - t • p ∈ D by rw [ht]; trivial
  have hs := L.add_mem (L.smul_mem t (mem p hp)) hz
  simpa [L] using hs

variable [FiniteDimensional ℝ V]

theorem count_bit (F : ℕ → System) (C : WeightedChart (F 2) S)
    (hi : (interior S).Nonempty) : K F 2 = Module.finrank ℝ V + 1 := by
  let e := LinearEquiv.ofBijective C.coords
    ⟨System.injective C.coords C.faithful, C.onto hi⟩
  rw [K, System.count, e.finrank_eq, Module.finrank_prod, Module.finrank_self, add_comm]

theorem dimension_choices (F : ℕ → System)
    (h2 : ∀ a b, 1 ≤ a → 1 ≤ b → LocalTables (F a) (F b) (F (a * b)))
    (h3 : ∀ n, 1 ≤ n → ProperFace (F n) (F (n + 1)))
    (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty) :
    ∃ r : ℕ, 1 ≤ r ∧ Module.finrank ℝ V + 1 = 2 ^ r ∧ Module.finrank ℝ V = 2 ^ r - 1 :=
  Counting.bit_dimension (K F) (count_multiplies F h2) (count_increases F h3) _
    (count_bit F C hi)
