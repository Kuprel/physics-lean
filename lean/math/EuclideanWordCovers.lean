import math.EuclideanWordSublattices

/-!
# Connected covers of the two-torus

The base is the real plane modulo integer translations. A subgroup H of ℤ² gives a
quotient of the plane and a projection to the base. We work with topological
covering maps and homeomorphisms commuting with their projections.
-/
namespace Theory.EuclideanWord.Strings.Torus
noncomputable section
set_option autoImplicit false

open Topology

/-- Embed both integer coordinates as translations of the universal cover. -/
def grid : ℤ × ℤ →+ ℝ × ℝ where
  toFun z := ((z.1 : ℝ), (z.2 : ℝ))
  map_zero' := by simp
  map_add' := by simp

theorem grid_embedding : IsClosedEmbedding grid :=
  Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real

theorem grid_discrete : IsDiscrete (grid.range : Set (ℝ × ℝ)) :=
  grid_embedding.isEmbedding.isInducing.isDiscrete_range

abbrev Base := (ℝ × ℝ) ⧸ grid.range

/-- The universal cover of the torus. -/
def plane : ℝ × ℝ →+ Base := QuotientAddGroup.mk' grid.range

theorem plane_cover : IsCoveringMap plane :=
  (grid.range.isAddQuotientCoveringMap_of_comm grid_discrete).isCoveringMap

theorem plane_surjective : Function.Surjective plane :=
  QuotientAddGroup.mk'_surjective _

theorem plane_grid (z : ℤ × ℤ) : plane (grid z) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨z, rfl⟩

variable (H : AddSubgroup (ℤ × ℤ))

/-- The plane modulo translations by H. -/
abbrev Total := (ℝ × ℝ) ⧸ H.map grid

def sheet : ℝ × ℝ →+ Total H := QuotientAddGroup.mk' (H.map grid)

theorem sheet_surjective : Function.Surjective (sheet H) :=
  QuotientAddGroup.mk'_surjective _

theorem sheet_cover : IsCoveringMap (sheet H) :=
  ((H.map grid).isAddQuotientCoveringMap_of_comm
    (grid_discrete.mono (H.map_le_range grid))).isCoveringMap

theorem total_connected : ConnectedSpace (Total H) :=
  (sheet_surjective H).connectedSpace (sheet_cover H).continuous

/-- Forget the choice of sheet. -/
def project : Total H →+ Base :=
  QuotientAddGroup.map (H.map grid) grid.range (AddMonoidHom.id _) (H.map_le_range grid)

theorem project_sheet (x : ℝ × ℝ) : project H (sheet H x) = plane x := rfl

theorem project_quotient : IsQuotientMap (project H) :=
  ((sheet_cover H).isQuotientMap (sheet_surjective H)).of_comp_isQuotientMap
    (plane_cover.isQuotientMap plane_surjective)

theorem grid_mem (z : ℤ × ℤ) : grid z ∈ H.map grid ↔ z ∈ H := by
  rw [AddSubgroup.mem_map]
  exact ⟨fun ⟨k,hk,e⟩ => grid_embedding.injective e ▸ hk, fun h => ⟨z,h,rfl⟩⟩

theorem sheet_grid (z : ℤ × ℤ) : sheet H (grid z) = 0 ↔ z ∈ H :=
  (QuotientAddGroup.eq_zero_iff _).trans (grid_mem H z)

/-- Integer translations map onto the fiber of the origin with kernel H. -/
theorem project_degree : Nat.card (project H).ker = H.index := by
  let f := (sheet H).comp grid
  have hk : f.ker = H := by
    ext z
    exact sheet_grid H z
  have hr : f.range = (project H).ker := by
    ext y
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨z, rfl⟩
      exact plane_grid z
    · obtain ⟨x, rfl⟩ := sheet_surjective H y
      intro h
      obtain ⟨z, rfl⟩ := (QuotientAddGroup.eq_zero_iff (N := grid.range) x).mp h
      exact ⟨z, rfl⟩
  rw [← hr, ← AddSubgroup.index_ker, hk]

/-- For positive index this is a covering map of degree equal to the index. -/
theorem project_cover (hp : 0 < H.index) : IsCoveringMap (project H) := by
  have : DiscreteTopology (H.map grid) :=
    isDiscrete_iff_discreteTopology.mp (grid_discrete.mono (H.map_le_range grid))
  have : IsClosed (H.map grid : Set (ℝ × ℝ)) := AddSubgroup.isClosed_of_discreteTopology
  have hf : Finite (project H).ker :=
    Nat.finite_of_card_ne_zero ((project_degree H).trans_ne hp.ne')
  have hd : IsDiscrete ((project H).ker : Set (Total H)) :=
    (Set.finite_coe_iff.mp hf).isDiscrete
  exact ((project_quotient H).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom hd).isCoveringMap

/-- All homeomorphisms over the base, with no assumption about being translations. -/
abbrev Deck {E : Type*} [TopologicalSpace E] (p : E → Base) :=
  {e : E ≃ₜ E // ∀ x, p (e x) = p x}

/-- Evaluation at the origin identifies every deck transformation with translation
by an element of the fiber. -/
def deckEquiv (hp : 0 < H.index) : Deck (project H) ≃ (project H).ker where
  toFun e := ⟨e.val 0, by rw [AddMonoidHom.mem_ker, e.property, map_zero]⟩
  invFun z := ⟨Homeomorph.addLeft z.val, fun x => by
    change project H (z.val + x) = project H x
    rw [map_add, AddMonoidHom.mem_ker.mp z.property, zero_add]⟩
  left_inv e := by
    have := total_connected H
    apply Subtype.ext
    apply Homeomorph.ext
    have he : (fun x => e.val 0 + x) = e.val := by
      refine (project_cover H hp).eq_of_comp_eq (continuous_const.add continuous_id)
        e.val.continuous ?_ 0 (add_zero _)
      funext x
      simp only [Function.comp_apply, map_add, e.property, map_zero, zero_add]
    exact congrFun he
  right_inv z := Subtype.ext (add_zero _)

theorem card_deck (hp : 0 < H.index) : Nat.card (Deck (project H)) = H.index :=
  (Nat.card_congr (deckEquiv H hp)).trans (project_degree H)

section Lifts
variable {E : Type*} [TopologicalSpace E] {p : E → Base}

/-- Two lifts of the plane that meet differ by a translation on the plane. -/
theorem lifts_translate (hp : IsCoveringMap p) {F G : C(ℝ × ℝ, E)}
    (hF : p ∘ F = plane) (hG : p ∘ G = plane) {x y : ℝ × ℝ} (hxy : F x = G y)
    (z : ℝ × ℝ) : F (z + (x - y)) = G z := by
  have he : plane x = plane y := by
    rw [← congrFun hF x, ← congrFun hG y, Function.comp_apply, Function.comp_apply, hxy]
  have heq : (fun u => F (u + (x - y))) = G := by
    refine hp.eq_of_comp_eq (F.continuous.comp (continuous_id.add continuous_const))
      G.continuous ?_ y ?_
    · rw [hG]
      funext u
      change p (F _) = _
      rw [show ∀ v, p (F v) = plane v from congrFun hF, map_add, map_sub, he, sub_self, add_zero]
    · simpa using hxy
  exact congrFun heq z

private theorem lift_open (hp : IsCoveringMap p) {F : C(ℝ × ℝ, E)} (hF : p ∘ F = plane) :
    IsOpenMap F := by
  have h : IsLocalHomeomorph (p ∘ F) := hF.symm ▸ plane_cover.isLocalHomeomorph
  exact (h.of_comp hp.isLocalHomeomorph F.continuous).isOpenMap

/-- A lift onto a connected cover is surjective. Distinct lift images are disjoint open sets. -/
theorem lift_surjective [PreconnectedSpace E] (hp : IsCoveringMap p)
    {F : C(ℝ × ℝ, E)} (hF : p ∘ F = plane) : Function.Surjective F := by
  have hc : IsClosed (Set.range F) := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_forall_mem_open.mpr fun e he => ?_
    obtain ⟨x,hx⟩ := plane_surjective (p e)
    obtain ⟨G, ⟨hGe,hG⟩, _⟩ := hp.existsUnique_continuousMap_lifts
      ⟨plane, plane_cover.continuous⟩ x e hx.symm
    refine ⟨Set.range G, ?_, (lift_open hp hG).isOpen_range, x, hGe⟩
    rintro _ ⟨y,rfl⟩ ⟨u,hu⟩
    exact he ⟨_, (lifts_translate hp hF hG hu x).trans hGe⟩
  exact Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hc, (lift_open hp hF).isOpen_range⟩
    (Set.range_nonempty F))

/-- The integer periods of a lift. -/
def periods (F : C(ℝ × ℝ, E)) : AddSubgroup (ℤ × ℤ) where
  carrier := {z | ∀ x, F (x + grid z) = F x}
  zero_mem' := by simp
  add_mem' := by
    intro z w hz hw x
    rw [map_add grid, ← add_assoc]
    exact (hw _).trans (hz x)
  neg_mem' := by
    intro z hz x
    rw [map_neg, ← sub_eq_add_neg]
    exact (show F (x - grid z + grid z) = F (x - grid z) from hz _).symm.trans
      (by rw [sub_add_cancel])

/-- No points are identified by a lift except translates by its periods. -/
theorem lift_eq_iff (hp : IsCoveringMap p) {F : C(ℝ × ℝ, E)} (hF : p ∘ F = plane)
    (x y : ℝ × ℝ) : -x + y ∈ (periods F).map grid ↔ F x = F y := by
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨k,hk,e⟩
    have h : F (x + grid k) = F x := hk x
    rw [e, add_neg_cancel_left] at h
    exact h.symm
  · intro h
    have hxy : plane x = plane y := by
      rw [← congrFun hF x, ← congrFun hF y, Function.comp_apply, Function.comp_apply, h]
    obtain ⟨k,hk⟩ := QuotientAddGroup.eq.mp hxy
    refine ⟨k, ?_, hk⟩
    intro z
    rw [hk, add_comm (-x), ← sub_eq_add_neg]
    exact lifts_translate hp hF hF h.symm z

/-- Factoring the lifted map through its periods gives a homeomorphism over the base. -/
theorem lift_quotient [PreconnectedSpace E] (hp : IsCoveringMap p)
    {F : C(ℝ × ℝ, E)} (hF : p ∘ F = plane) :
    ∃ e : Total (periods F) ≃ₜ E, ∀ x, p (e x) = project (periods F) x := by
  have hq := (lift_open hp hF).isQuotientMap F.continuous (lift_surjective hp hF)
  let e : Total (periods F) ≃ₜ Quotient (Setoid.ker F) :=
    Homeomorph.Quotient.congrRight (fun x y =>
      QuotientAddGroup.leftRel_apply.trans (lift_eq_iff hp hF x y))
  refine ⟨e.trans hq.homeomorph, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := sheet_surjective (periods F) x
  exact congrFun hF y

end Lifts

/-- An isomorphism over the torus forces equality of the two subgroups. The image
of the origin can be any point of the fiber, so first translate the second lift. -/
theorem project_unique {H K : AddSubgroup (ℤ × ℤ)} (hK : 0 < K.index)
    (e : Total H ≃ₜ Total K) (he : ∀ x, project K (e x) = project H x) : H = K := by
  have h : (fun x => e (sheet H x)) = fun x => e 0 + sheet K x := by
    refine (project_cover K hK).eq_of_comp_eq (e.continuous.comp (sheet_cover H).continuous)
      (continuous_const.add (sheet_cover K).continuous) ?_ 0 ?_
    · funext x
      simp only [Function.comp_apply, map_add, he, map_zero, zero_add, project_sheet]
    · simp
  ext z
  rw [← sheet_grid H, ← sheet_grid K, ← e.injective.eq_iff, congrFun h]
  simp

/-- All connected degree-n topological covers. No markings, preferred coordinates
or group structure are imposed on the domain. Degree is measured over the origin. -/
structure Cover (n : ℕ) where
  Space : Type
  [top : TopologicalSpace Space]
  [connected : ConnectedSpace Space]
  p : Space → Base
  cover : IsCoveringMap p
  degree : Nat.card (p ⁻¹' {0}) = n

attribute [instance] Cover.top Cover.connected

variable {n : ℕ}

/-- Homeomorphisms preserving the map to the base identify two covers. -/
def coverSetoid (n : ℕ) : Setoid (Cover n) where
  r C D := ∃ e : C.Space ≃ₜ D.Space, ∀ x, D.p (e x) = C.p x
  iseqv := {
    refl := fun C => ⟨Homeomorph.refl C.Space, fun _ => rfl⟩
    symm := by
      rintro C D ⟨e,h⟩
      refine ⟨e.symm, fun y => ?_⟩
      rw [← h, e.apply_symm_apply]
    trans := by
      rintro C D B ⟨e,h⟩ ⟨f,g⟩
      exact ⟨e.trans f, fun x => (g (e x)).trans (h x)⟩
  }

abbrev Classes (n : ℕ) := Quotient (coverSetoid n)

/-- A subgroup of index n gives a connected cover of degree n. -/
def model (hn : 0 < n) (L : {H : AddSubgroup (ℤ × ℤ) // H.index = n}) : Cover n where
  Space := Total L.val
  top := inferInstance
  connected := total_connected L.val
  p := project L.val
  cover := project_cover L.val (L.property.symm ▸ hn)
  degree := (project_degree L.val).trans L.property

def modelClass (hn : 0 < n) (L : {H : AddSubgroup (ℤ × ℤ) // H.index = n}) : Classes n :=
  Quotient.mk (coverSetoid n) (model hn L)

/-- An isomorphism over the base identifies both fibers. -/
def fiberCongr {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    {p : E → Base} {q : E' → Base} (e : E ≃ₜ E') (he : ∀ x, q (e x) = p x)
    (b : Base) : (p ⁻¹' {b}) ≃ (q ⁻¹' {b}) :=
  e.toEquiv.subtypeEquiv fun x => by
    change p x = b ↔ q (e x) = b
    rw [he]

/-- Every connected finite cover of the torus is a quotient by a sublattice. -/
theorem model_exists (hn : 0 < n) (C : Cover n) :
    ∃ L : {H : AddSubgroup (ℤ × ℤ) // H.index = n}, (coverSetoid n).r (model hn L) C := by
  have hpos : 0 < Nat.card (C.p ⁻¹' {0}) := C.degree.symm ▸ hn
  obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  have he' : C.p e = plane 0 := (show C.p e = 0 from he).trans (map_zero _).symm
  obtain ⟨F, ⟨_,hF⟩, _⟩ := C.cover.existsUnique_continuousMap_lifts
    ⟨plane, plane_cover.continuous⟩ 0 e he'
  obtain ⟨f,hf⟩ := lift_quotient C.cover hF
  have eg : (project (periods F)).ker ≃ (C.p ⁻¹' {0}) := fiberCongr f hf 0
  have hi : (periods F).index = n :=
    (project_degree _).symm.trans ((Nat.card_congr eg).trans C.degree)
  exact ⟨⟨periods F, hi⟩, f, hf⟩

theorem model_bijective (hn : 0 < n) : Function.Bijective (modelClass hn) := by
  constructor
  · intro L M he
    obtain ⟨e,he'⟩ := Quotient.exact he
    exact Subtype.ext (project_unique (M.property.symm ▸ hn) e he')
  · intro u
    obtain ⟨C,rfl⟩ := Quotient.exists_rep u
    obtain ⟨L,h⟩ := model_exists hn C
    exact ⟨L, Quotient.sound h⟩

/-- The sheet count measured at the origin holds at every point. -/
theorem card_fiber (hn : 0 < n) (C : Cover n) (b : Base) : Nat.card (C.p ⁻¹' {b}) = n := by
  obtain ⟨L,e,he⟩ := model_exists hn C
  have hq := project_quotient L.val
  obtain ⟨x,hx⟩ := hq.surjective b
  let u : (project L.val).ker ≃ ((project L.val) ⁻¹' {b}) :=
    (Homeomorph.addLeft x).toEquiv.subtypeEquiv fun y => by
      change project L.val y = 0 ↔ project L.val (x + y) = b
      rw [map_add, hx, add_eq_left]
  exact (Nat.card_congr (u.trans (fiberCongr e he b)).symm).trans
    ((project_degree L.val).trans L.property)

/-- Transport deck transformations along an isomorphism by conjugation. -/
def deckCongr {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    {p : E → Base} {q : E' → Base} (e : E ≃ₜ E') (he : ∀ x, q (e x) = p x) :
    Deck p ≃ Deck q where
  toFun f := ⟨e.symm.trans (f.val.trans e), fun y => by
    change q (e (f.val (e.symm y))) = q y
    rw [he, f.property, ← he, e.apply_symm_apply]⟩
  invFun f := ⟨e.trans (f.val.trans e.symm), fun x => by
    change p (e.symm (f.val (e x))) = p x
    rw [← he, e.apply_symm_apply, f.property, he]⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    simp
  right_inv f := by
    apply Subtype.ext
    ext x
    simp

/-- Every connected degree-n cover of the torus has exactly n deck transformations. -/
theorem card_deck_cover (hn : 0 < n) (C : Cover n) : Nat.card (Deck C.p) = n := by
  obtain ⟨L,e,he⟩ := model_exists hn C
  exact (Nat.card_congr (deckCongr e he).symm).trans
    ((card_deck L.val (L.property.symm ▸ hn)).trans L.property)

/-- The number of isomorphism classes of connected degree-n covers of the torus. -/
theorem card_classes (hn : 0 < n) : Nat.card (Classes n) = ArithmeticFunction.sigma 1 n :=
  (Nat.card_congr (Equiv.ofBijective _ (model_bijective hn)).symm).trans (card_sublattices hn)

/-- The automorphism count descends to unmarked covers. -/
def deckCount (Q : Classes n) : ℕ :=
  Quotient.lift (fun C : Cover n => Nat.card (Deck C.p)) (by
    rintro C D ⟨e,he⟩
    exact Nat.card_congr (deckCongr e he)) Q

theorem deckCount_eq (hn : 0 < n) (Q : Classes n) : deckCount Q = n := by
  obtain ⟨C, rfl⟩ := Quotient.exists_rep Q
  exact card_deck_cover hn C

open Filter
open scoped Nat Real

/-- A connected worldsheet of positive degree, up to isomorphism over the target. -/
abbrev Worldsheet := Σ n : ℕ+, Classes (n : ℕ)

/-- In one orientation, each connected cover contributes its area weight divided
by its number of deck transformations. -/
def weight (t : ℝ) (S : Worldsheet) : ℝ :=
  Real.exp (-(t / 2)) ^ (S.1 : ℕ) / (deckCount S.2 : ℝ)

theorem weight_degree (t : ℝ) (m : ℕ+) :
    HasSum (fun Q : Classes (m : ℕ) => weight t ⟨m,Q⟩)
      ((ArithmeticFunction.sigma 1 (m : ℕ) : ℝ) / ((m : ℕ) : ℝ) *
        Real.exp (-(t / 2)) ^ (m : ℕ)) := by
  have hf : Finite (Classes (m : ℕ)) :=
    Nat.finite_of_card_ne_zero ((card_classes m.pos).trans_ne
      (ArithmeticFunction.sigma_pos_iff.mpr m.pos).ne')
  let := Fintype.ofFinite (Classes (m : ℕ))
  have hs := hasSum_fintype (fun Q : Classes (m : ℕ) => weight t ⟨m,Q⟩)
  convert hs using 1
  simp only [weight, deckCount_eq m.pos, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, card_classes m.pos, nsmul_eq_mul]
  ring

/-- Absolute convergence over individual isomorphism classes, without first
grouping the terms by degree. -/
theorem weight_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (weight t) (-Real.log (ThermalCircle.euler (t / 2))) := by
  have h := log_euler (half_pos ht)
  refine h.sigma_of_hasSum (weight_degree t) ?_
  have hnonneg : ∀ S, 0 ≤ weight t S := fun S => by unfold weight; positivity
  refine (summable_sigma_of_nonneg hnonneg).mpr ⟨fun m => (weight_degree t m).summable, ?_⟩
  exact (h.congr_fun fun m => (weight_degree t m).tsum_eq).summable

/-- The large-N SU(N) free energy sums over actual connected covers of the torus. -/
theorem torusZSU_covers {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => Real.log (torusZSU N t)) atTop (𝓝 (2 * ∑' S, weight t S)) := by
  rw [(weight_hasSum ht).tsum_eq, ← (log_euler (half_pos ht)).tsum_eq]
  exact torusZSU_free_energy ht

/-- For U(N) the same sum is accompanied by the abelian charge. -/
theorem torusZ_covers {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => Real.log (torusZ N t)) atTop
      (𝓝 (Real.log (∑' m : ℤ, Winding.fluxWeight t m) + 2 * ∑' S, weight t S)) := by
  rw [(weight_hasSum ht).tsum_eq, ← (log_euler (half_pos ht)).tsum_eq]
  exact torusZ_free_energy ht

end
end Theory.EuclideanWord.Strings.Torus
