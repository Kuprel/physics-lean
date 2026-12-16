import FromAxioms.BitCoords

/-!
# Reading a pair in the coordinates of its two bits

Use the weighted chart of a bit and the local table of its pair. The two systems
`A` and `P` can be taken to be `F 2` and `F 4` with the very same table used for
the count. The coordinates include the weight until we restrict to normalized
states. The hypotheses on product odds, changes and the particular face of the subspace conditions
are separate from the linear identification.
-/

namespace FromAxioms.PairTables

open Set Matrix ThreeDimensions TwoBits BitCoords StateCount
open scoped TensorProduct

noncomputable section

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Set V} {A P : StateCount.System} (C : WeightedChart A S)
  (L : LocalTables A A P) (K : V ≃ᵃ[ℝ] (Coord n → ℝ))

/-- The constant term of an affine rule multiplies the weight. -/
def weightedRule : (V →ᵃ[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ (ℝ × V) :=
  (AffineMap.toConstProdLinearMap ℝ).trans
    (((LinearMap.ringLmapEquivSelf ℝ ℝ ℝ).symm.prodCongr (LinearEquiv.refl ℝ _)).trans
      (Module.dualProdDualEquivDual ℝ ℝ V))

def homog : (V →ᵃ[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ A.Space :=
  C.coords.dualMap ∘ₗ weightedRule.toLinearMap

theorem homog_apply (e : V →ᵃ[ℝ] ℝ) (x : A.Space) :
    homog C e x = (C.coords x).1 * e 0 + e.linear (C.coords x).2 := rfl

theorem homog_unit (e : V →ᵃ[ℝ] ℝ) {x : A.Space} {a : V} (hx : C.coords x = (1, a)) :
    homog C e x = e a := by
  rw [homog_apply, hx, one_mul, add_comm]
  exact (congrFun e.decomp a).symm

local notation "𝟙" => AffineMap.const ℝ V (1 : ℝ)

/-- Apply two linear functionals to the joint tensor, including correlations. -/
def pairOdds (z : P.Space) : (V →ᵃ[ℝ] ℝ) →ₗ[ℝ] (V →ᵃ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  (TensorProduct.curry ((TensorProduct.dualDistrib ℝ A.Space A.Space).flip
    (L.table z))).compl₁₂ (homog C) (homog C)

theorem pairOdds_apply (z : P.Space) (e f : V →ᵃ[ℝ] ℝ) :
    pairOdds C L z e f =
      TensorProduct.dualDistrib ℝ A.Space A.Space (homog C e ⊗ₜ homog C f) (L.table z) :=
  rfl

/-- Total weight uses the original sure test on each side. -/
def total : P.Space →ₗ[ℝ] ℝ :=
  TensorProduct.dualDistrib ℝ A.Space A.Space (homog C 𝟙 ⊗ₜ homog C 𝟙) ∘ₗ L.table

def normalized : Set P.Space := {z ∈ P.cone | total C L z = 1}

def readings (z : P.Space) : Rule n →ₗ[ℝ] Rule n →ₗ[ℝ] ℝ :=
  (pairOdds C L z).compl₁₂ (ruleOf K).toLinearMap (ruleOf K).toLinearMap

theorem readings_sure (z : P.Space) : readings C L K z sure sure = total C L z := by
  change pairOdds C L z (ruleOf K sure) (ruleOf K sure) = _
  rw [ruleOf_sure]
  rfl

/-- The marginal vectors and the correlation matrix, all scaled by the weight. -/
def pairTriple : P.Space →ₗ[ℝ] Pair n where
  toFun z := tripleOf (readings C L K z)
  map_add' x y := by
    ext <;> simp [tripleOf, readings, pairOdds_apply, LinearMap.compl₁₂_apply]
  map_smul' t x := by
    ext <;> simp [tripleOf, readings, pairOdds_apply, LinearMap.compl₁₂_apply]

def pairStates : Set (Pair n) := pairTriple C L K '' normalized C L

/-- Every pair of affine rules gives exactly the original joint reading. -/
theorem odds_pairTriple {z : P.Space} (hz : total C L z = 1) (e f : Rule n) :
    odds (pairTriple C L K z) e f = pairOdds C L z (ruleOf K e) (ruleOf K f) := by
  change odds (tripleOf (readings C L K z)) e f = _
  rw [odds_tripleOf _ ((readings_sure C L K z).trans hz)]
  rfl

theorem pairOdds_product {x y : A.Space} {a b : V} {z : P.Space}
    (hx : C.coords x = (1, a)) (hy : C.coords y = (1, b))
    (hz : L.table z = x ⊗ₜ[ℝ] y) (e f : V →ᵃ[ℝ] ℝ) :
    pairOdds C L z e f = e a * f b := by
  rw [pairOdds_apply, hz, TensorProduct.dualDistrib_apply, homog_unit C e hx, homog_unit C f hy]

/-- On independent preparations the correlation matrix is the outer product. -/
theorem pairTriple_product {x y : A.Space} {a b : V} {z : P.Space}
    (hx : C.coords x = (1, a)) (hy : C.coords y = (1, b))
    (hz : L.table z = x ⊗ₜ[ℝ] y) :
    pairTriple C L K z = (K a, K b, vecMulVec (K a) (K b)) := by
  change tripleOf (readings C L K z) = _
  ext <;> simp [tripleOf, readings, LinearMap.compl₁₂_apply,
    pairOdds_product C L hx hy hz, ruleOf_apply, TwoBits.eval, axisRule, sure, vecMulVec]

theorem product_mem_pairStates (hK : K '' S = unitBall n)
    {a b : Coord n → ℝ} (ha : a ∈ unitBall n) (hb : b ∈ unitBall n) :
    (a, b, vecMulVec a b) ∈ pairStates C L K := by
  have prep (v) (hv : v ∈ S) : ∃ x ∈ A.cone, C.coords x = (1, v) :=
    C.image.symm.subset ⟨1, zero_le_one, v, hv, (one_smul _ _).symm⟩
  obtain ⟨u, hu, rfl⟩ := hK.symm.subset ha
  obtain ⟨v, hv, rfl⟩ := hK.symm.subset hb
  obtain ⟨x, hx, hcx⟩ := prep u hu
  obtain ⟨y, hy, hcy⟩ := prep v hv
  obtain ⟨z, hz, ht⟩ := L.prepare x hx y hy
  refine ⟨z, ⟨hz, ?_⟩, pairTriple_product C L K hcx hcy ht⟩
  change pairOdds C L z 𝟙 𝟙 = 1
  rw [pairOdds_product C L hcx hcy ht]
  simp

/-- Nonnegative readings on the cone for every pair of allowed single-bit tests. -/
def LocalOddsNonneg : Prop :=
  ∀ z ∈ P.cone, ∀ e f : V →ᵃ[ℝ] ℝ, (∀ a ∈ S, 0 ≤ e a ∧ e a ≤ 1) →
    (∀ b ∈ S, 0 ≤ f b ∧ f b ≤ 1) → 0 ≤ pairOdds C L z e f

theorem pairStates_products (hK : K '' S = unitBall n) (hp : LocalOddsNonneg C L) :
    ∀ ω ∈ pairStates C L K, ∀ e f, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f := by
  rintro _ ⟨z, ⟨hz, ht⟩, rfl⟩ e f he hf
  rw [odds_pairTriple C L K ht]
  exact hp z hz _ _ ((isMeasurement_iff K hK e).mp he) ((isMeasurement_iff K hK f).mp hf)

/-- local tomography and independent preparations listed separately, for the premise audit. -/
theorem product_odds_of_parts (T : LocalTomography A A P) (h : ProductPreparations T)
    (hK : K '' S = unitBall n) (hp : LocalOddsNonneg C (T.withProducts h)) :
    ∀ ω ∈ pairStates C (T.withProducts h) K, ∀ e f,
      IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f :=
  pairStates_products C _ K hK hp

/-! ## Separation and the full span -/

/-- Separate measurements span the dual of the table. Only faithfulness of the
chart and separation by the table are used for this direction. -/
theorem readings_injective : Function.Injective (readings C L K) := by
  have ho : Function.Surjective (homog C) :=
    (LinearMap.dualMap_surjective_of_injective
      (System.injective C.coords C.faithful)).comp weightedRule.surjective
  intro x y h
  apply System.injective L.table L.separates
  apply (Module.evalEquiv ℝ (A.Space ⊗[ℝ] A.Space)).injective
  apply (TensorProduct.dualDistribEquiv ℝ A.Space A.Space).dualMap.injective
  ext p q
  obtain ⟨e, rfl⟩ := ho p
  obtain ⟨f, rfl⟩ := ho q
  obtain ⟨u, rfl⟩ := (ruleOf K).surjective e
  obtain ⟨v, rfl⟩ := (ruleOf K).surjective f
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

theorem pairTriple_injOn : InjOn (pairTriple C L K) (normalized C L) := by
  intro x hx y hy he
  apply readings_injective C L K
  refine LinearMap.ext fun e => LinearMap.ext fun f => ?_
  exact (odds_pairTriple C L K hx.2 e f).symm.trans
    ((congrArg (fun ω => odds ω e f) he).trans (odds_pairTriple C L K hy.2 e f))

theorem total_pairTriple_injective :
    Function.Injective ((total C L).prod (pairTriple C L K)) := by
  intro x y h
  have hw : total C L x = total C L y := congrArg Prod.fst h
  have ht : pairTriple C L K x = pairTriple C L K y := congrArg Prod.snd h
  apply readings_injective C L K
  let b := (Module.Basis.singleton Unit ℝ).prod (Pi.basisFun ℝ (Coord n))
  have h₀ (u) : b (Sum.inl u) = sure := by simp [b, sure]
  have h₁ (i) : b (Sum.inr i) = axisRule i := by simp [b, axisRule]
  refine LinearMap.ext_basis b b fun i j => ?_
  rcases i with u | i <;> rcases j with v | j
  · rw [h₀, readings_sure, readings_sure, hw]
  · rw [h₀, h₁]
    exact congrArg (fun ω : Pair n => ω.2.1 j) ht
  · rw [h₁, h₀]
    exact congrArg (fun ω : Pair n => ω.1 i) ht
  · rw [h₁, h₁]
    exact congrArg (fun ω : Pair n => ω.2.2 i j) ht

def bitEquiv (hi : (interior S).Nonempty) : A.Space ≃ₗ[ℝ] ℝ × V :=
  LinearEquiv.ofBijective C.coords ⟨System.injective C.coords C.faithful, C.onto hi⟩

/-- Independent preparations give the reverse dimension bound on the span. -/
def pairEquiv [FiniteDimensional ℝ V] (hi : (interior S).Nonempty) : P.Space ≃ₗ[ℝ] ℝ × Pair n := by
  have hd : Module.finrank ℝ P.Space = Module.finrank ℝ (ℝ × Pair n) := by
    rw [show Module.finrank ℝ P.Space = A.count * A.count from L.count_product]
    simp only [StateCount.System.count, (bitEquiv C hi).finrank_eq, Pair,
      Module.finrank_prod, K.linear.finrank_eq, Module.finrank_fintype_fun_eq_card,
      Module.finrank_matrix, Module.finrank_self]
    ring
  have hinj := total_pairTriple_injective C L K
  exact LinearEquiv.ofBijective _ ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩

theorem pairEquiv_apply [FiniteDimensional ℝ V] (hi : (interior S).Nonempty) (z : P.Space) :
    pairEquiv C L K hi z = (total C L z, pairTriple C L K z) := rfl

/-! ## The specified face of the subspace conditions -/

/-- The extra the subspace conditions datum selects the zero face of the mismatch test. Consecutive
faces for the count alone need not select this one. Use the yes state as the
chosen pole in `BitCoords.exists_coord_chart`. -/
structure PairFaceIsBit where
  face : ProperFace A P
  test : V →ᵃ[ℝ] ℝ
  valid : ∀ v ∈ S, 0 ≤ test v ∧ test v ≤ 1
  poleState : V
  pure : poleState ∈ S.extremePoints ℝ
  yes : test poleState = 1
  no : ∃ b ∈ S, test b = 0
  weight : ∀ x, total C L (face.embed x) = (C.coords x).1
  mismatch : ∀ z, face.effect z =
    pairOdds C L z test (𝟙 - test) + pairOdds C L z (𝟙 - test) test

section Face

variable [FiniteDimensional ℝ V] (hK : K '' S = unitBall n) (hp : LocalOddsNonneg C L)
  (D : PairFaceIsBit C L) (hpole : K D.poleState = pole n)

include hK hp hpole in
theorem shared_iff {z : P.Space} (hz : z ∈ normalized C L) :
    pairTriple C L K z ∈ sharedBit (pairStates C L K) ↔ D.face.effect z = 0 := by
  have hy := ruleOf_yes_pole K hK D.pure.1 hpole D.test D.valid D.yes D.no
  have hn : ruleOf K (yes (-pole n)) = 𝟙 - D.test := by
    have he : yes (-pole n) = sure - yes (pole n) := by
      apply Prod.ext <;> norm_num [yes, sure]
    rw [he, map_sub, ruleOf_sure, hy]
  have hv : ∀ a ∈ S, 0 ≤ (𝟙 - D.test) a ∧ (𝟙 - D.test) a ≤ 1 := by
    intro a ha
    change 0 ≤ 1 - D.test a ∧ 1 - D.test a ≤ 1
    constructor <;> linarith [D.valid a ha]
  have hm : pairTriple C L K z ∈ pairStates C L K := mem_image_of_mem _ hz
  rw [mem_sharedBit_iff_odds, and_iff_right hm, odds_pairTriple C L K hz.2,
    odds_pairTriple C L K hz.2, hy, hn, D.mismatch]
  exact (add_eq_zero_iff_of_nonneg (hp z hz.1 _ _ D.valid hv)
    (hp z hz.1 _ _ hv D.valid)).symm

include hK hp hpole in
/-- The embedding at weight one is affine and injective even outside the ball. -/
theorem sharedIsBit_of_properFace (hi : (interior S).Nonempty) :
    SharedIsBit (pairStates C L K) := by
  let B := bitEquiv C hi
  let f := ((pairTriple C L K ∘ₗ D.face.embed ∘ₗ B.symm.toLinearMap).toAffineMap).comp
    ((AffineMap.const ℝ _ (1 : ℝ)).prod K.symm.toAffineMap)
  have hf (u) : f u = pairTriple C L K (D.face.embed (B.symm (1, K.symm u))) := rfl
  have hc (v) : C.coords (B.symm (1, v)) = (1, v) := B.apply_symm_apply _
  have hw (v) : total C L (D.face.embed (B.symm (1, v))) = 1 := by
    rw [D.weight, hc]
  refine ⟨f, ?_, ?_⟩
  · intro u v he
    rw [hf, hf] at he
    have he' := total_pairTriple_injective C L K
      (Prod.ext ((hw _).trans (hw _).symm) he)
    have hb := B.symm.injective (System.injective D.face.embed D.face.faithful he')
    exact K.symm.injective (congrArg Prod.snd hb)
  · ext ω
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hK.symm.subset hu
      rw [hf, K.symm_apply_apply]
      have hx : B.symm (1, v) ∈ A.cone := by
        obtain ⟨x, hx, he⟩ := C.image.symm.subset
          (show ∃ t : ℝ, 0 ≤ t ∧ ∃ a ∈ S, ((1 : ℝ), v) = t • ((1 : ℝ), a) from
            ⟨1, zero_le_one, v, hv, (one_smul _ _).symm⟩)
        exact (show x = B.symm (1, v) from B.injective (he.trans (hc v).symm)) ▸ hx
      have hm := D.face.face.subset (mem_image_of_mem _ hx)
      exact (shared_iff C L K hK hp D hpole ⟨hm.1, hw v⟩).mpr hm.2
    · intro hω
      obtain ⟨z, hz, rfl⟩ := (mem_sharedBit_iff_odds.mp hω).1
      obtain ⟨x, hx, rfl⟩ := D.face.face.symm.subset
        ⟨hz.1, (shared_iff C L K hK hp D hpole hz).mp hω⟩
      obtain ⟨t, _, a, ha, he⟩ := C.image.subset (mem_image_of_mem _ hx)
      have ht := hz.2
      rw [D.weight, he, Prod.smul_fst, smul_eq_mul, mul_one] at ht
      rw [ht, one_smul] at he
      refine ⟨K a, hK.subset (mem_image_of_mem _ ha), ?_⟩
      rw [hf, K.symm_apply_apply, ← show B x = (1, a) from he, B.symm_apply_apply]

end Face

/-! ## Reversible changes at weight one -/

theorem pairStates_convex : Convex ℝ (pairStates C L K) := by
  apply Convex.linear_image
  intro x hx y hy a b ha hb hab
  refine ⟨P.plus (P.scale hx.1 a ha) (P.scale hy.1 b hb), ?_⟩
  rw [map_add, map_smul, map_smul, hx.2, hy.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  exact hab

/-- The topological inputs for averaging can be stated on the weight-one
hyperplane in its full coordinates. Convexity already follows from the cone. -/
structure RegularBase : Prop where
  compact : IsCompact (pairStates C L K)
  interior_nonempty : (interior (pairStates C L K)).Nonempty

variable {H : Type*} [Group H]

/-- An action on weighted preparations. No fixed normalized state is assumed. -/
structure PairAction (H : Type*) [Group H] where
  act : H →* (P.Space ≃ₗ[ℝ] P.Space)
  cone : ∀ g, MapsTo (act g) P.cone P.cone
  weight : ∀ g z, total C L (act g z) = total C L z

variable [FiniteDimensional ℝ V] (hi : (interior S).Nonempty) (D : PairAction C L H)

def atOne : Pair n →ᵃ[ℝ] P.Space :=
  (pairEquiv C L K hi).symm.toLinearMap.toAffineMap.comp
    ((AffineMap.const ℝ _ (1 : ℝ)).prod (AffineMap.id ℝ _))

theorem atOne_spec (ω : Pair n) :
    total C L (atOne C L K hi ω) = 1 ∧ pairTriple C L K (atOne C L K hi ω) = ω :=
  Prod.mk.inj ((pairEquiv C L K hi).apply_symm_apply (1, ω))

theorem atOne_triple {z : P.Space} (hz : total C L z = 1) :
    atOne C L K hi (pairTriple C L K z) = z := by
  apply (pairEquiv C L K hi).injective
  rw [pairEquiv_apply, pairEquiv_apply, (atOne_spec C L K hi _).1,
    (atOne_spec C L K hi _).2, hz]

def onTriples (g : H) : Pair n →ᵃ[ℝ] Pair n :=
  ((pairTriple C L K ∘ₗ (D.act g).toLinearMap).toAffineMap).comp (atOne C L K hi)

theorem onTriples_apply (g : H) {z : P.Space} (hz : total C L z = 1) :
    onTriples C L K hi D g (pairTriple C L K z) = pairTriple C L K (D.act g z) := by
  change pairTriple C L K (D.act g (atOne C L K hi _)) = _
  rw [atOne_triple C L K hi hz]

theorem onTriples_one (ω : Pair n) : onTriples C L K hi D 1 ω = ω := by
  change pairTriple C L K (D.act 1 (atOne C L K hi ω)) = ω
  rw [map_one]
  exact (atOne_spec C L K hi ω).2

theorem onTriples_mul (g h : H) (ω : Pair n) :
    onTriples C L K hi D (g * h) ω =
      onTriples C L K hi D g (onTriples C L K hi D h ω) := by
  change pairTriple C L K (D.act (g * h) (atOne C L K hi ω)) =
    onTriples C L K hi D g (pairTriple C L K (D.act h (atOne C L K hi ω)))
  rw [onTriples_apply _ _ _ _ _ _ ((D.weight _ _).trans (atOne_spec C L K hi ω).1), map_mul]
  rfl

theorem onTriples_inv (g : H) : Function.LeftInverse (onTriples C L K hi D g⁻¹)
    (onTriples C L K hi D g) := by
  intro ω
  rw [← onTriples_mul, inv_mul_cancel, onTriples_one]

/-- The image group need not act faithfully before taking the image. -/
def pairRepresentation : H →* (Pair n ≃ᵃ[ℝ] Pair n) where
  toFun g := AffineEquiv.ofBijective (φ := onTriples C L K hi D g)
    ⟨(onTriples_inv C L K hi D g).injective, fun ω =>
      ⟨onTriples C L K hi D g⁻¹ ω, by rw [← onTriples_mul, mul_inv_cancel, onTriples_one]⟩⟩
  map_one' := AffineEquiv.ext (onTriples_one C L K hi D)
  map_mul' g h := AffineEquiv.ext (onTriples_mul C L K hi D g h)

def pairGroup : Subgroup (Pair n ≃ᵃ[ℝ] Pair n) := (pairRepresentation C L K hi D).range

theorem pairGroup_preserves {T : Pair n ≃ᵃ[ℝ] Pair n} (hT : T ∈ pairGroup C L K hi D) :
    T '' pairStates C L K = pairStates C L K := by
  have hsub (U : Pair n ≃ᵃ[ℝ] Pair n) (hU : U ∈ pairGroup C L K hi D) :
      MapsTo U (pairStates C L K) (pairStates C L K) := by
    obtain ⟨g, rfl⟩ := hU
    rintro _ ⟨z, ⟨hz, ht⟩, rfl⟩
    exact ⟨_, ⟨D.cone g hz, (D.weight g z).trans ht⟩, (onTriples_apply C L K hi D g ht).symm⟩
  exact Subset.antisymm (hsub T hT).image_subset fun ω hω =>
    ⟨T.symm ω, hsub _ ((pairGroup C L K hi D).inv_mem hT) hω, T.apply_symm_apply ω⟩

/-! ## Locality on the weighted tables -/

variable {G : Type*} [Group G] (ρ : G →* (V →L[ℝ] V))

def liftChange (g : G) : A.Space →ₗ[ℝ] A.Space :=
  (bitEquiv C hi).symm.toLinearMap ∘ₗ
    (LinearMap.id.prodMap (ρ g).toLinearMap) ∘ₗ C.coords

/-- One group element realizes the two weighted changes on every table. -/
def LocalChanges : Prop :=
  ∀ g h : G, ∃ k : H, ∀ z, L.table (D.act k z) =
    TensorProduct.map (liftChange C hi ρ g) (liftChange C hi ρ h) (L.table z)

omit [FiniteDimensional ℝ V] in
private theorem unit_ext {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f g : A.Space →ₗ[ℝ] W)
    (h : ∀ v, f ((bitEquiv C hi).symm (1, v)) = g ((bitEquiv C hi).symm (1, v))) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨⟨t, v⟩, rfl⟩ := (bitEquiv C hi).symm.surjective x
  have he : (t, v) = ((1 : ℝ), v) + (t - 1) • ((1 : ℝ), (0 : V)) := by
    ext <;> simp
  rw [he, map_add, map_smul, map_add, map_add, map_smul, map_smul, h, h]

omit [FiniteDimensional ℝ V] in
/-- Testing a linear identity on all independent tables suffices on the span. -/
theorem product_ext {W : Type*} [AddCommGroup W] [Module ℝ W] (f g : P.Space →ₗ[ℝ] W)
    (h : ∀ a b z, L.table z =
      (bitEquiv C hi).symm (1, a) ⊗ₜ[ℝ] (bitEquiv C hi).symm (1, b) → f z = g z) : f = g := by
  let T := LinearEquiv.ofBijective L.table ⟨System.injective L.table L.separates, L.onto⟩
  have he : f ∘ₗ T.symm.toLinearMap = g ∘ₗ T.symm.toLinearMap := by
    apply TensorProduct.ext
    apply unit_ext C hi
    intro a
    apply unit_ext C hi
    intro b
    exact h a b _ (T.apply_symm_apply _)
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := T.symm.surjective z
  exact DFunLike.congr_fun he x

variable {c : V} (h0 : K c = 0) (hc : ∀ g, ρ g c = c) (hloc : LocalChanges C L hi D ρ)

include h0 hc hloc in
theorem localPair_mem (g h : G) :
    ∃ T ∈ pairGroup C L K hi D, ∀ ω,
      T ω = Turns.localPair (coordMatrix ρ K g) (coordMatrix ρ K h) ω := by
  obtain ⟨k, hk⟩ := hloc g h
  let U := Turns.localPair (coordMatrix ρ K g) (coordMatrix ρ K h)
  have he : pairTriple C L K ∘ₗ (D.act k).toLinearMap = U ∘ₗ pairTriple C L K := by
    apply product_ext C L hi
    intro a b z hz
    let B := bitEquiv C hi
    have hb (x) : C.coords (B.symm (1, x)) = (1, x) := B.apply_symm_apply _
    have hl (r : G) (x) : C.coords (liftChange C hi ρ r (B.symm (1, x))) = (1, ρ r x) := by
      change B (B.symm ((C.coords (B.symm (1, x))).1, ρ r (C.coords (B.symm (1, x))).2)) = _
      rw [B.apply_symm_apply, hb]
    have ht := hk z
    rw [hz, TensorProduct.map_tmul] at ht
    change pairTriple C L K (D.act k z) = U (pairTriple C L K z)
    rw [pairTriple_product C L K (hl g a) (hl h b) ht,
      pairTriple_product C L K (hb a) (hb b) hz, coordMatrix_mulVec ρ K h0 hc,
      coordMatrix_mulVec ρ K h0 hc]
    simp [U, Turns.localPair, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  refine ⟨_, ⟨k, rfl⟩, fun ω => ?_⟩
  change pairTriple C L K (D.act k (atOne C L K hi ω)) = U ω
  exact (DFunLike.congr_fun he (atOne C L K hi ω)).trans
    (congrArg U (atOne_spec C L K hi ω).2)

include h0 hc hloc in
theorem pairStates_local (g h : G) :
    ∀ ω ∈ pairStates C L K,
      Turns.localPair (coordMatrix ρ K g) (coordMatrix ρ K h) ω ∈ pairStates C L K := by
  obtain ⟨T, hT, he⟩ := localPair_mem C L K hi D ρ h0 hc hloc g h
  intro ω hω
  rw [← he]
  exact (pairGroup_preserves C L K hi D hT).subset (mem_image_of_mem _ hω)

end

end FromAxioms.PairTables
