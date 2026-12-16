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
The joint table need not itself be a product.

This structure bundles two assumptions. `table` and `separates` are local tomography, local
tomography. `prepare`, that independent preparations of the parts are states of
the pair, is a separate assumption that local tomography does not state. It is kept for
compatibility; `LocalTomography` and `ProductPreparations` below name the two
parts apart, and `count_multiplies_of_parts` uses them. -/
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

/-- **local tomography alone.** Separate measurements on the two parts, with their correlations,
give a table that tells weighted preparations of the pair apart. -/
structure LocalTomography (A B P : System) where
  table : P.Space →ₗ[ℝ] A.Space ⊗[ℝ] B.Space
  separates : InjOn table P.cone

/-- **Product preparations**, an assumption beside local tomography. Independent preparations of
the parts give a preparation of the pair whose table is the product. -/
def ProductPreparations {A B P : System} (T : LocalTomography A B P) : Prop :=
  ∀ a ∈ A.cone, ∀ b ∈ B.cone, ∃ z ∈ P.cone, T.table z = a ⊗ₜ[ℝ] b

/-- local tomography and product preparations together are the bundle `LocalTables`. -/
def LocalTomography.withProducts {A B P : System} (T : LocalTomography A B P)
    (h : ProductPreparations T) : LocalTables A B P :=
  ⟨T.table, T.separates, h⟩

/-- the subspace conditions for one extra outcome. The old states are identified with the zero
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

/-- `count_multiplies` with local tomography and product preparations as two named hypotheses. -/
theorem count_multiplies_of_parts (F : ℕ → System)
    (h2 : ∀ a b, 1 ≤ a → 1 ≤ b → LocalTomography (F a) (F b) (F (a * b)))
    (hprod : ∀ a b ha hb, ProductPreparations (h2 a b ha hb)) :
    Counting.CountMultiplies (K F) :=
  fun a b ha hb => ((h2 a b ha hb).withProducts (hprod a b ha hb)).count_product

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

/-- `dimension_choices` with local tomography and product preparations as two named hypotheses. -/
theorem dimension_choices_of_parts (F : ℕ → System)
    (h2 : ∀ a b, 1 ≤ a → 1 ≤ b → LocalTomography (F a) (F b) (F (a * b)))
    (hprod : ∀ a b ha hb, ProductPreparations (h2 a b ha hb))
    (h3 : ∀ n, 1 ≤ n → ProperFace (F n) (F (n + 1)))
    (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty) :
    ∃ r : ℕ, 1 ≤ r ∧ Module.finrank ℝ V + 1 = 2 ^ r ∧ Module.finrank ℝ V = 2 ^ r - 1 :=
  dimension_choices F (fun a b ha hb => (h2 a b ha hb).withProducts (hprod a b ha hb)) h3 C hi

/-! ## A witness: classical probability -/

/-- The classical system with `N` levels: lists of `N` weights, none negative. -/
abbrev classicalSystem (N : ℕ) : System.{0} where
  V := Fin N → ℝ
  states := {x | ∀ i, 0 ≤ x i}
  zero := fun _ => le_refl 0
  plus hx hy i := add_nonneg (hx i) (hy i)
  scale hx _ ht i := mul_nonneg ht (hx i)

/-- Every list is a difference of two lists of nonnegative weights. -/
theorem classical_span (N : ℕ) : span ℝ (classicalSystem N).states = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x = (fun i => max (x i) 0) - fun i => max (-x i) 0 := by
    funext i
    simp only [Pi.sub_apply]
    rcases le_total 0 (x i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [hx]
  exact sub_mem (subset_span fun i => le_max_right _ _) (subset_span fun i => le_max_right _ _)

/-- The span of the classical states is the whole space of lists. -/
def classicalEquiv (N : ℕ) : (classicalSystem N).Space ≃ₗ[ℝ] (Fin N → ℝ) :=
  LinearEquiv.ofTop _ (classical_span N)

theorem classicalEquiv_apply {N : ℕ} (x : (classicalSystem N).Space) :
    classicalEquiv N x = (x : Fin N → ℝ) := rfl

theorem classical_mem_cone {N : ℕ} (x : (classicalSystem N).Space) :
    x ∈ (classicalSystem N).cone ↔ ∀ i, 0 ≤ classicalEquiv N x i := Iff.rfl

/-- The joint list of a product: entry `(i, j)` is `x i * y j`. -/
def productList (a b : ℕ) : (Fin a → ℝ) ⊗[ℝ] (Fin b → ℝ) →ₗ[ℝ] (Fin (a * b) → ℝ) :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y k => x (finProdFinEquiv.symm k).1 * y (finProdFinEquiv.symm k).2
          map_add' := fun y z => by funext k; simp [mul_add]
          map_smul' := fun t y => by funext k; simp; ring }
      map_add' := fun x z => by ext y k; simp [add_mul]
      map_smul' := fun t x => by ext y k; simp; ring }

theorem productList_tmul {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) (k : Fin (a * b)) :
    productList a b (x ⊗ₜ y) k =
      x (finProdFinEquiv.symm k).1 * y (finProdFinEquiv.symm k).2 := rfl

theorem productList_bijective (a b : ℕ) : Function.Bijective (productList a b) := by
  have hs : Function.Surjective (productList a b) := by
    intro z
    refine ⟨∑ k, z k • (Pi.single (finProdFinEquiv.symm k).1 (1 : ℝ) ⊗ₜ[ℝ]
      Pi.single (finProdFinEquiv.symm k).2 (1 : ℝ)), ?_⟩
    funext l
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single l]
    · rw [map_smul, Pi.smul_apply, productList_tmul]
      simp
    · intro k _ hk
      rw [map_smul, Pi.smul_apply, productList_tmul]
      have hne : finProdFinEquiv.symm k ≠ finProdFinEquiv.symm l :=
        fun h => hk (finProdFinEquiv.symm.injective h)
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1.symm h2.symm) hne
      all_goals simp
    · simp
  refine ⟨?_, hs⟩
  rwa [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  rw [Module.finrank_tensorProduct]
  simp

/-- The joint lists of two classical systems, as a linear equivalence with the products. -/
def productEquiv (a b : ℕ) : (Fin a → ℝ) ⊗[ℝ] (Fin b → ℝ) ≃ₗ[ℝ] (Fin (a * b) → ℝ) :=
  LinearEquiv.ofBijective (productList a b) (productList_bijective a b)

/-- **Classical systems meet local tomography and product preparations.** The list of a pair is its table
of joint weights, which separate measurements read off entry by entry. -/
def classicalTables (a b : ℕ) :
    LocalTables (classicalSystem a) (classicalSystem b) (classicalSystem (a * b)) where
  table := (TensorProduct.congr (classicalEquiv a) (classicalEquiv b)).symm.toLinearMap ∘ₗ
    (productEquiv a b).symm.toLinearMap ∘ₗ (classicalEquiv (a * b)).toLinearMap
  separates := by
    intro x _ y _ h
    simpa using h
  prepare := by
    intro x hx y hy
    let p := productList a b (classicalEquiv a x ⊗ₜ classicalEquiv b y)
    refine ⟨(classicalEquiv (a * b)).symm p, ?_, ?_⟩
    · intro k
      change 0 ≤ classicalEquiv (a * b) ((classicalEquiv (a * b)).symm p) k
      rw [LinearEquiv.apply_symm_apply]
      exact mul_nonneg (hx _) (hy _)
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.apply_symm_apply]
      rw [LinearEquiv.symm_apply_eq, TensorProduct.congr_tmul, LinearEquiv.symm_apply_eq]
      rfl

/-- Pad a list of `n` weights with a zero at the end. -/
def padZero (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  LinearMap.pi fun k => if h : k.val < n then LinearMap.proj ⟨k.val, h⟩ else 0

theorem padZero_apply {n : ℕ} (x : Fin n → ℝ) (k : Fin (n + 1)) :
    padZero n x k = if h : k.val < n then x ⟨k.val, h⟩ else 0 := by
  unfold padZero
  split_ifs <;> simp [*]

theorem padZero_castSucc {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : padZero n x i.castSucc = x i := by
  rw [padZero_apply]
  simp

theorem padZero_last {n : ℕ} (x : Fin n → ℝ) : padZero n x (Fin.last n) = 0 := by
  rw [padZero_apply, dif_neg (by simp)]

/-- **Classical systems meet the subspace conditions.** The lists of `n` weights sit inside the lists of `n + 1`
as the ones whose last weight is zero, the zero face of the effect that reads the last
weight. -/
def classicalFace (n : ℕ) : ProperFace (classicalSystem n) (classicalSystem (n + 1)) where
  embed := (classicalEquiv (n + 1)).symm.toLinearMap ∘ₗ padZero n ∘ₗ (classicalEquiv n).toLinearMap
  faithful := by
    intro x _ y _ h
    apply (classicalEquiv n).injective
    funext i
    have := congrArg (fun z => classicalEquiv (n + 1) z i.castSucc) h
    simpa [padZero_castSucc] using this
  effect := LinearMap.proj (Fin.last n) ∘ₗ (classicalEquiv (n + 1)).toLinearMap
  nonneg := fun b hb => hb (Fin.last n)
  face := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun k => ?_, ?_⟩
      · change 0 ≤ classicalEquiv (n + 1) ((classicalEquiv (n + 1)).symm _) k
        rw [LinearEquiv.apply_symm_apply, padZero_apply]
        split_ifs
        · exact hx _
        · exact le_rfl
      · simp [padZero_last]
    · rintro ⟨hz, hz0⟩
      refine ⟨(classicalEquiv n).symm fun i => classicalEquiv (n + 1) z i.castSucc, ?_, ?_⟩
      · intro i
        change 0 ≤ classicalEquiv n
          ((classicalEquiv n).symm fun i => classicalEquiv (n + 1) z i.castSucc) i
        rw [LinearEquiv.apply_symm_apply]
        exact hz _
      · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearEquiv.apply_symm_apply]
        rw [LinearEquiv.symm_apply_eq]
        funext k
        rw [padZero_apply]
        split_ifs with hk
        · rfl
        · have hk' : k = Fin.last n := Fin.ext (by have := k.isLt; simp at hk ⊢; omega)
          rw [hk']
          exact hz0.symm
  possible := by
    refine ⟨(classicalEquiv (n + 1)).symm (Pi.single (Fin.last n) 1), fun k => ?_, ?_⟩
    · change 0 ≤ classicalEquiv (n + 1)
        ((classicalEquiv (n + 1)).symm (Pi.single (Fin.last n) (1 : ℝ))) k
      rw [LinearEquiv.apply_symm_apply, Pi.single_apply]
      split_ifs <;> norm_num
    · simp

/-- Total weight, and the weight of the second outcome. -/
def bitCoords : (Fin 2 → ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x 0 + x 1, x 1)
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · change (x 0 + y 0) + (x 1 + y 1) = (x 0 + x 1) + (y 0 + y 1)
      ring
    · rfl
  map_smul' t x := by
    refine Prod.ext ?_ ?_
    · change t * x 0 + t * x 1 = t * (x 0 + x 1)
      ring
    · rfl

theorem bitCoords_apply (x : Fin 2 → ℝ) : bitCoords x = (x 0 + x 1, x 1) := rfl

/-- The weight chart of the classical bit: total weight, and the weight of the second
outcome. The normalized states are the segment from 0 to 1. -/
def classicalChart : WeightedChart (classicalSystem 2) (Icc (0 : ℝ) 1) where
  coords := bitCoords ∘ₗ (classicalEquiv 2).toLinearMap
  faithful := by
    intro x _ y _ h
    apply (classicalEquiv 2).injective
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, bitCoords_apply,
      Prod.mk.injEq] at h
    funext i
    fin_cases i
    · change classicalEquiv 2 x 0 = classicalEquiv 2 y 0
      linarith [h.1, h.2]
    · exact h.2
  image := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h0 : 0 ≤ classicalEquiv 2 x 0 := hx 0
      have h1 : 0 ≤ classicalEquiv 2 x 1 := hx 1
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, bitCoords_apply]
      set p := classicalEquiv 2 x 0
      set q := classicalEquiv 2 x 1
      rcases eq_or_lt_of_le (add_nonneg h0 h1) with ht | ht
      · refine ⟨0, le_rfl, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        have hq : q = 0 := by linarith
        rw [← ht, hq, zero_smul]
        rfl
      · refine ⟨p + q, ht.le, q / (p + q), ⟨by positivity, ?_⟩, ?_⟩
        · rw [div_le_one ht]; linarith
        · rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, mul_div_cancel₀ _ ht.ne']
    · rintro ⟨t, ht, x, hx, rfl⟩
      refine ⟨(classicalEquiv 2).symm ![t * (1 - x), t * x], fun i => ?_, ?_⟩
      · change 0 ≤ classicalEquiv 2 ((classicalEquiv 2).symm ![t * (1 - x), t * x]) i
        rw [LinearEquiv.apply_symm_apply]
        fin_cases i
        · exact mul_nonneg ht (by linarith [hx.2])
        · exact mul_nonneg ht hx.1
      · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearEquiv.apply_symm_apply, bitCoords_apply, Prod.smul_mk, smul_eq_mul]
        refine Prod.ext ?_ ?_
        · change t * (1 - x) + t * x = t * 1
          ring
        · rfl

/-- **The hypotheses of the count can hold together.** Classical probability, with `N`
nonnegative weights for `N` levels, meets local tomography, product preparations, the
zero-face form of the subspace conditions and the weight chart, with the segment from 0 to 1 as its bit. -/
theorem classical_meets_count_hypotheses :
    (∀ a b, 1 ≤ a → 1 ≤ b → Nonempty (LocalTables (classicalSystem a) (classicalSystem b)
      (classicalSystem (a * b)))) ∧
    (∀ n, 1 ≤ n → Nonempty (ProperFace (classicalSystem n) (classicalSystem (n + 1)))) ∧
    Nonempty (WeightedChart (classicalSystem 2) (Icc (0 : ℝ) 1)) ∧
    (interior (Icc (0 : ℝ) 1)).Nonempty :=
  ⟨fun a b _ _ => ⟨classicalTables a b⟩, fun n _ => ⟨classicalFace n⟩, ⟨classicalChart⟩,
    by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩⟩

/-- **local tomography and product preparations can hold together.** For each pair of classical systems
the table of `classicalTables` is local tomography, and product preparations hold for it. -/
theorem classical_meets_parts (a b : ℕ) :
    ∃ T : LocalTomography (classicalSystem a) (classicalSystem b) (classicalSystem (a * b)),
      ProductPreparations T :=
  ⟨⟨(classicalTables a b).table, (classicalTables a b).separates⟩,
    (classicalTables a b).prepare⟩

/-- **The count applied to the witness.** For classical probability `dimension_choices`
gives `r = 1`: the bit is a segment, of dimension `2 ^ 1 - 1 = 1`. -/
theorem classical_dimension_choices :
    ∃ r : ℕ, 1 ≤ r ∧ Module.finrank ℝ ℝ + 1 = 2 ^ r ∧ Module.finrank ℝ ℝ = 2 ^ r - 1 :=
  dimension_choices classicalSystem (fun a b _ _ => classicalTables a b)
    (fun n _ => classicalFace n)
    classicalChart (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩)
