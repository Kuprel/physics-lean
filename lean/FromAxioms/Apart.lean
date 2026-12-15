import FromAxioms.Products

/-!
# Which joint preparations does separate control guarantee?

Each lab can obtain any of its local states, and its readings are unaffected
by the other setting. This only prescribes marginals. Conditioning forces
factorization when the right marginal is extreme. Convexity and closure
then give existence of a product for every mixed state too.

These are operational inputs beyond local tomography. The locked example
has both local ranges and valid conditioning, yet lacks separate control.
-/

namespace FromAxioms.Apart
open StateCount Set Products
open scoped TensorProduct
noncomputable section

variable {A B P : StateCount.System}

/-- A total-weight functional is positive on every nonzero preparation. -/
structure Weight (A : StateCount.System) where
  total : Module.Dual ℝ A.Space
  pos : ∀ x ∈ A.cone, x ≠ 0 → 0 < total x

def base (u : Weight A) : Set A.Space := {x ∈ A.cone | u.total x = 1}

theorem base_convex (u : Weight A) : Convex ℝ (base u) := by
  intro x hx y hy a b ha hb hab
  refine ⟨A.plus (A.scale hx.1 a ha) (A.scale hy.1 b hb), ?_⟩
  rw [map_add, map_smul, map_smul, hx.2, hy.2, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, hab]

theorem normalize (u : Weight A) {x : A.Space} (hx : x ∈ A.cone) (hne : x ≠ 0) :
    ∃ a ∈ base u, x = u.total x • a := by
  have ht := u.pos x hx hne
  refine ⟨(u.total x)⁻¹ • x, ⟨A.scale hx _ (inv_nonneg.mpr ht.le), ?_⟩, ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  · rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

theorem extreme_ray (v : Weight B) {b : B.Space} (hb : b ∈ (base v).extremePoints ℝ)
    (x : B.Space) (hx : x ∈ B.cone) (y : B.Space) (hy : y ∈ B.cone) (he : x + y = b) :
    ∃ r : ℝ, x = r • b := by
  by_cases h : x = 0
  · exact ⟨0,by rw [zero_smul,h]⟩
  by_cases k : y = 0
  · exact ⟨1,by simpa [k] using he⟩
  obtain ⟨a,ha,he₁⟩ := normalize v hx h
  obtain ⟨c,hc,he₂⟩ := normalize v hy k
  have ht : v.total x + v.total y = 1 := by rw [← map_add, he, hb.1.2]
  have hs : b ∈ openSegment ℝ a c :=
    ⟨_,_,v.pos x hx h,v.pos y hy k,ht,by rwa [← he₁, ← he₂]⟩
  exact ⟨v.total x, (mem_extremePoints.mp hb).2 a ha c hc hs |>.1 ▸ he₁⟩

variable (T : LocalTomography A B P) (u : Weight A) (v : Weight B)
  (E : Set (Module.Dual ℝ A.Space))

/-- A yes or no result on the left leaves a valid weighted preparation on the right. -/
def Conditions : Prop :=
  ∀ z ∈ P.cone, ∀ e ∈ E, slice (T.table z) e ∈ B.cone ∧
    slice (T.table z) (u.total - e) ∈ B.cone

/-- Only the two individual lists of probabilities are specified. -/
def Marginals (a : A.Space) (b : B.Space) (z : P.Space) : Prop :=
  z ∈ P.cone ∧ (∀ e ∈ E, v.total (slice (T.table z) e) = e a) ∧
    slice (T.table z) u.total = b

def Compatible : Prop :=
  ∀ a ∈ base u, ∀ b ∈ base v, ∃ z, Marginals T u v E a b z

theorem compatible_of_products (hp : ProductPreparations T) : Compatible T u v E := by
  intro a ha b hb
  obtain ⟨z,hz,he⟩ := hp a ha.1 b hb.1
  refine ⟨z,hz,fun e _ => ?_,?_⟩
  · rw [he, slice_product, map_smul, hb.2, smul_eq_mul, mul_one]
  · rw [he, slice_product, ha.2, one_smul]

theorem product_of_extreme (hs : Submodule.span ℝ E = ⊤)
    (hc : Conditions T u E) {a : A.Space} {b : B.Space} {z : P.Space}
    (hb : b ∈ (base v).extremePoints ℝ) (hz : Marginals T u v E a b z) :
    T.table z = a ⊗ₜ[ℝ] b :=
  pure_marginal_product u.total v.total E hs hb.1.2 (extreme_ray v hb)
    (hc z hz.1) hz.2.1 hz.2.2

/-- Distinguish weighted preparations using a system's own tests. -/
def Separates (E : Set (Module.Dual ℝ A.Space)) : Prop :=
  ∀ x ∈ A.cone, ∀ y ∈ A.cone, (∀ e ∈ E, e x = e y) → x = y

theorem span_tests (hs : Separates E) : Submodule.span ℝ E = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℝ A.Space).surjective φ
  obtain ⟨a,ha,b,hb,rfl⟩ := A.difference x
  have he : a = b := by
    apply hs a ha b hb
    intro e h
    have hz : e (a - b) = 0 :=
      (Submodule.mem_dualAnnihilator _).mp hφ e (Submodule.subset_span h)
    exact sub_eq_zero.mp ((map_sub e a b).symm.trans hz)
  rw [he, sub_self, map_zero]

/-- Each lab calibrates its own source with the other control fixed.
Changing the distant control leaves local readings unchanged. No joint
probability for two nontrivial tests is prescribed. -/
structure SeparateLabs (I J : Type*) where
  run : I → J → P.Space
  valid : ∀ i j, run i j ∈ P.cone
  left : ∀ a ∈ base u, ∃ i j, ∀ e ∈ E, v.total (slice (T.table (run i j)) e) = e a
  right : ∀ b ∈ base v, ∃ i j, slice (T.table (run i j)) u.total = b
  noSignalLeft : ∀ i j j' e, e ∈ E → v.total (slice (T.table (run i j)) e) =
    v.total (slice (T.table (run i j')) e)
  noSignalRight : ∀ i i' j, slice (T.table (run i j)) u.total =
    slice (T.table (run i' j)) u.total

variable {I J : Type*}

theorem compatible_of_labs (d : SeparateLabs T u v E I J) : Compatible T u v E := by
  intro a ha b hb
  obtain ⟨i,j₀,hi⟩ := d.left a ha
  obtain ⟨i₀,j,hj⟩ := d.right b hb
  exact ⟨d.run i j,d.valid i j,
    fun e he => (d.noSignalLeft i j j₀ e he).trans (hi e he),
    (d.noSignalRight i i₀ j).trans hj⟩

/-- Choose finite coordinates to express closedness and compactness on
the algebraic spaces in StateCount. -/
def coords (W : Type*) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :=
  (Module.finBasis ℝ W).equivFun

def CompactBase (v : Weight B) := IsCompact (coords B.Space '' base v)

def ClosedCone (P : StateCount.System) := IsClosed (coords P.Space '' P.cone)


/-- Tomography makes the table an embedding on the whole linear span. -/
theorem closed_tables (hc : ClosedCone P) :
    IsClosed (coords (A.Space ⊗[ℝ] B.Space) '' (T.table '' P.cone)) := by
  let f := coords (A.Space ⊗[ℝ] B.Space)
  let g := coords P.Space
  let L := f.toLinearMap ∘ₗ T.table ∘ₗ g.symm.toLinearMap
  have hi : Function.Injective L :=
    f.injective.comp ((StateCount.System.injective T.table T.separates).comp g.symm.injective)
  have h := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have he : L '' (g '' P.cone) = f '' (T.table '' P.cone) := by
    rw [image_image, image_image]
    simp [L]
  rw [← he]
  exact h.isClosedMap _ hc

theorem normalized_products (hs : Separates E) (hc : Conditions T u E)
    (hb : CompactBase v) (hp : ClosedCone P) (hm : Compatible T u v E)
    {a : A.Space} (ha : a ∈ base u) {b : B.Space} (hy : b ∈ base v) :
    a ⊗ₜ[ℝ] b ∈ T.table '' P.cone := by
  let f := coords (A.Space ⊗[ℝ] B.Space)
  let g := coords B.Space
  let L := f.toLinearMap ∘ₗ TensorProduct.mk ℝ A.Space B.Space a ∘ₗ g.symm.toLinearMap
  let S := L ⁻¹' (f '' (T.table '' P.cone))
  have hclosed : IsClosed S :=
    (closed_tables T hp).preimage L.continuous_of_finiteDimensional
  have hcone : Convex ℝ P.cone :=
    fun _ hx _ hy r s hr hs _ => P.plus (P.scale hx r hr) (P.scale hy s hs)
  have hconv : Convex ℝ S :=
    ((hcone.linear_image T.table).linear_image f.toLinearMap).linear_preimage L
  have he (y : B.Space) : g y ∈ S ↔ a ⊗ₜ[ℝ] y ∈ T.table '' P.cone := by
    change f (a ⊗ₜ[ℝ] g.symm (g y)) ∈ f '' (T.table '' P.cone) ↔ _
    rw [g.symm_apply_apply, f.injective.mem_set_image]
  have hsub : (g '' base v).extremePoints ℝ ⊆ S := by
    rw [← image_extremePoints g]
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz⟩ := hm a ha y hy.1
    exact (he y).mpr ⟨z,hz.1,product_of_extreme T u v E (span_tests E hs) hc hy hz⟩
  have hk : closure (convexHull ℝ ((g '' base v).extremePoints ℝ)) = g '' base v :=
    closure_convexHull_extremePoints hb ((base_convex v).linear_image g.toLinearMap)
  have h := closure_minimal (convexHull_min hsub hconv) hclosed
  rw [hk] at h
  exact (he b).mp (h (mem_image_of_mem _ hy))

/-- With valid conditional states and the stated topological hypotheses,
product existence is equivalent to joint availability of arbitrary marginals. -/
theorem products_iff_marginals (hs : Separates E) (hc : Conditions T u E)
    (hb : CompactBase v) (hp : ClosedCone P) :
    ProductPreparations T ↔ Compatible T u v E := by
  refine ⟨compatible_of_products T u v E, ?_⟩
  intro hm x hx y hy
  by_cases h : x = 0
  · exact ⟨0,P.zero,by simp [h]⟩
  by_cases k : y = 0
  · exact ⟨0,P.zero,by simp [k]⟩
  obtain ⟨a,ha,he⟩ := normalize u hx h
  obtain ⟨b,hb',he'⟩ := normalize v hy k
  obtain ⟨z,hz,ht⟩ := normalized_products T u v E hs hc hb hp hm ha hb'
  refine ⟨u.total x • v.total y • z,
    P.scale (P.scale hz _ (v.pos y hy k).le) _ (u.pos x hx h).le, ?_⟩
  rw [map_smul, map_smul, ht, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    ← he, ← he']

/-- Every requested product is attainable. The original device may still
produce correlations when both requested marginals are mixed. -/
theorem products_of_separate_labs (hs : Separates E) (hc : Conditions T u E)
    (hb : CompactBase v) (hp : ClosedCone P) (d : SeparateLabs T u v E I J) :
    ProductPreparations T :=
  (products_iff_marginals T u v E hs hc hb hp).mpr (compatible_of_labs T u v E d)

structure Setup where
  alice : Weight A
  bob : Weight B
  tests : Set (Module.Dual ℝ A.Space)
  separates : Separates tests
  conditions : Conditions T alice tests
  compact : CompactBase bob
  closed : ClosedCone P
  labs : SeparateLabs T alice bob tests (base alice) (base bob)

theorem Setup.products (d : Setup T) : ProductPreparations T :=
  products_of_separate_labs T _ _ _ d.separates d.conditions d.compact d.closed d.labs

theorem count_of_labs (F : ℕ → StateCount.System)
    (t : ∀ a b, 1 ≤ a → 1 ≤ b → LocalTomography (F a) (F b) (F (a * b)))
    (d : ∀ a b ha hb, Setup (t a b ha hb)) : Counting.CountMultiplies (StateCount.K F) :=
  count_multiplies_of_parts F t fun a b ha hb => Setup.products _ (d a b ha hb)

theorem dimension_choices_of_labs {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Set V} (F : ℕ → StateCount.System)
    (t : ∀ a b, 1 ≤ a → 1 ≤ b → LocalTomography (F a) (F b) (F (a * b)))
    (d : ∀ a b ha hb, Setup (t a b ha hb))
    (faces : ∀ n, 1 ≤ n → ProperFace (F n) (F (n + 1)))
    (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty) :
    ∃ r : ℕ, 1 ≤ r ∧ Module.finrank ℝ V + 1 = 2 ^ r ∧ Module.finrank ℝ V = 2 ^ r - 1 :=
  Counting.bit_dimension (StateCount.K F) (count_of_labs F t d)
    (count_increases F faces) _ (count_bit F C hi)

theorem quaternion_excluded (F : ℕ → StateCount.System)
    (t : LocalTomography (F 2) (F 2) (F 4)) (d : Setup t)
    (h2 : (F 2).count = Counting.Kquaternion 2)
    (h4 : (F 4).count = Counting.Kquaternion 4) : False := by
  have h := (t.withProducts (Setup.products t d)).count_product
  rw [h2,h4] at h
  revert h
  decide

/-- A preparation protocol can take the ordinary settings of two labs as
its controls. The initial choice of a joint state fixes its marginals only. -/
def labs_of_compatible (h : Compatible T u v E)
    (ha : (base u).Nonempty) (hb : (base v).Nonempty) :
    SeparateLabs T u v E (base u) (base v) := by
  choose f hf using fun a : base u => fun b : base v => h a a.property b b.property
  exact ⟨f, fun i j => (hf i j).1,
    fun a h => ⟨⟨a,h⟩, ⟨_,hb.some_mem⟩, (hf _ _).2.1⟩,
    fun b h => ⟨⟨_,ha.some_mem⟩, ⟨b,h⟩, (hf _ _).2.2⟩,
    fun i j k e he => ((hf i j).2.1 e he).trans ((hf i k).2.1 e he).symm,
    fun i k j => (hf i j).2.2.trans (hf k j).2.2.symm⟩

/-! ## A pair allowing all local states individually need not allow their joint choice. -/

local notation "Bit" => classicalSystem 2

def locked : LocalTomography (Bit) (Bit) (Bit) where
  table := ∑ i : Fin 2, LinearMap.toSpanSingleton ℝ _ (outcome i ⊗ₜ[ℝ] outcome i)
    ∘ₗ readAt i
  separates := by
    intro x _ y _ he
    apply (classicalEquiv 2).injective
    funext i
    have h := congrArg (fun t : (Bit).Space ⊗[ℝ] (Bit).Space =>
      readAt i (slice t (readAt i))) he
    simp [Fin.sum_univ_two, slice, readAt, outcome, Pi.single_apply] at h
    fin_cases i <;> simpa using h

def mass (n : ℕ) : Weight (classicalSystem n) where
  total := ∑ i, (LinearMap.proj i) ∘ₗ (classicalEquiv n).toLinearMap
  pos x hx h := by
    have hm : ∃ i, 0 < classicalEquiv n x i := by
      by_contra! he
      apply h
      apply (classicalEquiv n).injective
      funext i
      rw [map_zero]
      exact le_antisymm (he i) (hx i)
    simpa [LinearMap.sum_apply] using Finset.sum_pos'
      (s := Finset.univ) (f := classicalEquiv n x) (fun j _ => hx j)
      (hm.imp fun _ h => ⟨Finset.mem_univ _,h⟩)

theorem mass_apply {n} (x : (classicalSystem n).Space) :
    (mass n).total x = ∑ i, classicalEquiv n x i := by simp [mass,LinearMap.sum_apply]

theorem locked_marginals (x : (Bit).Space) (hx : x ∈ (Bit).cone) :
    Marginals locked (mass 2) (mass 2) (range readAt) x x x := by
  refine ⟨hx,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    fin_cases i <;>
      simp [locked, Fin.sum_univ_two, slice, readAt, outcome, mass]
  · apply (classicalEquiv 2).injective
    funext i
    fin_cases i <;>
      simp [locked, Fin.sum_univ_two, slice, readAt, outcome, mass]

theorem locked_without_products : ¬ ProductPreparations locked := by
  intro hp
  obtain ⟨z,_,hz⟩ := hp _ (outcome_mem 0) _ (outcome_mem 1)
  have h := congrArg (fun t : (Bit).Space ⊗[ℝ] (Bit).Space =>
    readAt 1 (slice t (readAt 0))) hz
  simp [locked, Fin.sum_univ_two, slice, readAt, outcome] at h

def read {n : ℕ} (i : Fin n) : Module.Dual ℝ (classicalSystem n).Space :=
  LinearMap.proj i ∘ₗ (classicalEquiv n).toLinearMap

theorem classical_separates (n : ℕ) : Separates (range (@read n)) := by
  intro x _ y _ he
  exact (classicalEquiv n).injective (funext fun i => he _ ⟨i,rfl⟩)

theorem classical_closed (n : ℕ) : ClosedCone (classicalSystem n) := by
  let f := (classicalEquiv n).symm.trans (coords (classicalSystem n).Space)
  have he : coords (classicalSystem n).Space '' (classicalSystem n).cone =
      f '' Set.Ici (0 : Fin n → ℝ) := by
    change _ = (coords (classicalSystem n).Space ∘ (classicalEquiv n).symm) '' _
    rw [image_comp, LinearEquiv.image_eq_preimage_symm (classicalEquiv n).symm,
      LinearEquiv.symm_symm]
    rfl
  unfold ClosedCone
  rw [he]
  exact f.toContinuousLinearEquiv.toHomeomorph.isClosedMap _ isClosed_Ici

theorem classical_compact (n : ℕ) : CompactBase (mass n) := by
  let f := (classicalEquiv n).symm.trans (coords (classicalSystem n).Space)
  let S := {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  have he : coords (classicalSystem n).Space '' base (mass n) = f '' S := by
    change _ = (coords (classicalSystem n).Space ∘ (classicalEquiv n).symm) '' _
    rw [image_comp, LinearEquiv.image_eq_preimage_symm (classicalEquiv n).symm,
      LinearEquiv.symm_symm]
    congr 1
    ext x
    simp [S, base, classical_mem_cone, mass_apply]
  have hc : IsCompact S := by
    refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
    · intro x hx
      refine ⟨hx.1,fun i => ?_⟩
      exact (Finset.single_le_sum (f := x) (fun j _ => hx.1 j)
        (Finset.mem_univ i)).trans_eq hx.2
  unfold CompactBase
  rw [he]
  exact hc.image f.toLinearMap.continuous_of_finiteDimensional

def classicalTomography (n m : ℕ) : LocalTomography
    (classicalSystem n) (classicalSystem m) (classicalSystem (n*m)) :=
  ⟨(classicalTables n m).table, (classicalTables n m).separates⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 900000 in
theorem classical_slice {n m : ℕ} (x : (classicalSystem (n*m)).Space) (i : Fin n) (j : Fin m) :
    classicalEquiv m (slice ((classicalTomography n m).table x) (read i)) j =
      classicalEquiv (n*m) x (finProdFinEquiv (i,j)) := by
  let f := (TensorProduct.congr (classicalEquiv n) (classicalEquiv m)).trans (productEquiv n m)
  have he (t : (classicalSystem n).Space ⊗[ℝ] (classicalSystem m).Space) :
      classicalEquiv m (slice t (read i)) j = f t (finProdFinEquiv (i,j)) := by
    induction t with
    | zero => simp [slice]
    | add a b ha hb => simp [slice] at ha hb ⊢; rw [ha,hb]
    | tmul a b =>
      rw [slice_product, map_smul, Pi.smul_apply, smul_eq_mul]
      simp only [f, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
      change _ = productList n m (classicalEquiv n a ⊗ₜ[ℝ] classicalEquiv m b) _
      rw [productList_tmul, Equiv.symm_apply_apply]
      rfl
  rw [he]
  exact congrFun (f.apply_symm_apply (classicalEquiv (n*m) x)) _

theorem classical_conditions (n m : ℕ) :
    Conditions (classicalTomography n m) (mass n) (range read) := by
  rintro z hz _ ⟨i,rfl⟩
  have h (k : Fin n) (j : Fin m) :
      0 ≤ classicalEquiv m (slice ((classicalTomography n m).table z) (read k)) j := by
    rw [classical_slice]
    exact hz _
  refine ⟨h i,?_⟩
  rw [classical_mem_cone]
  intro j
  have he : (mass n).total = ∑ k, read k := rfl
  rw [he, map_sub, map_sum, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply]
  exact sub_nonneg.mpr (Finset.single_le_sum (fun k _ => h k j) (Finset.mem_univ i))

theorem classical_nonempty (n : ℕ) (hn : 1 ≤ n) : (base (mass n)).Nonempty := by
  refine ⟨(classicalEquiv n).symm (Pi.single ⟨0,hn⟩ 1),?_,?_⟩
  · rw [classical_mem_cone, LinearEquiv.apply_symm_apply]
    intro i
    simp [Pi.single_apply]; split <;> norm_num
  · simp [mass_apply]

def classical_setup {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Setup (classicalTomography n m) :=
  ⟨mass n, mass m, range read, classical_separates n, classical_conditions n m,
    classical_compact m, classical_closed _,
    labs_of_compatible _ _ _ _ (compatible_of_products _ _ _ _ (classicalTables n m).prepare)
      (classical_nonempty n hn) (classical_nonempty m hm)⟩

theorem classical_count : Counting.CountMultiplies (StateCount.K classicalSystem) :=
  count_of_labs classicalSystem (fun n m _ _ => classicalTomography n m)
    (fun _ _ hn hm => classical_setup hn hm)


theorem locked_conditions : Conditions locked (mass 2) (range readAt) := by
  rintro z hz _ ⟨i,rfl⟩
  constructor <;> rw [classical_mem_cone] <;> intro j <;>
    fin_cases i <;> fin_cases j <;>
    simp [locked, Fin.sum_univ_two, slice, readAt, outcome, mass] <;>
    exact hz _

theorem locked_no_labs (I J : Type*) :
    IsEmpty (SeparateLabs locked (mass 2) (mass 2) (range readAt) I J) :=
  ⟨fun d => locked_without_products
    (products_of_separate_labs locked _ _ _ (classical_separates 2)
      locked_conditions (classical_compact 2) (classical_closed 2) d)⟩

end
end FromAxioms.Apart
