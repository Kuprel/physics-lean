import math.Apart
import math.PairTables
import math.SeparateLabs
import math.ProductOdds

/-!
# What is supplied by the face axiom for the count?

Index the classical simplex with n² vertices by n. The count, all joint
tables and all consecutive face inclusions work. The index is just a
label in this example. The system labelled 2 has four distinguishable
preparations. This tests exactly the consecutive-face formulation, which
does not specify operational capacity.
-/
namespace Theory.CountFaces
open StateCount PairTables Set
open scoped TensorProduct
noncomputable section

abbrev family (n : ℕ) := classicalSystem (n ^ 2)

theorem count (n : ℕ) : StateCount.K family n = n ^ 2 := by
  unfold StateCount.K System.count
  rw [(classicalEquiv (n^2)).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

def tables (a b : ℕ) : LocalTables (family a) (family b) (family (a * b)) := by
  unfold family
  rw [mul_pow]
  exact classicalTables _ _

/-- Extending a list by as many zeros as necessary selects an exposed face. -/
def inclusion {a b : ℕ} (h : a < b) :
    ProperFace (classicalSystem a) (classicalSystem b) := by
  let C := classicalEquiv b
  let f : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ) := LinearMap.pi fun i =>
    if hi : i.val < a then LinearMap.proj ⟨i.val,hi⟩ else 0
  have hf (x) (i : Fin b) : f x i = if hi : i.val < a then x ⟨i.val,hi⟩ else 0 := by
    unfold f; split_ifs <;> simp [*]
  let J := Finset.univ.filter (fun i : Fin b => a ≤ i.val)
  let e : Module.Dual ℝ (classicalSystem b).Space := ∑ i ∈ J, Apart.read i
  have he x : e x = ∑ i ∈ J, C x i := by simp [e,Apart.read,C,LinearMap.sum_apply]
  let g := C.symm.toLinearMap ∘ₗ f ∘ₗ (classicalEquiv a).toLinearMap
  have hg x : C (g x) = f (classicalEquiv a x) := C.apply_symm_apply _
  refine ⟨g,?_,e,?_,?_,?_⟩
  · intro x _ y _ eq
    have h' := congrArg C eq
    rw [hg,hg] at h'
    apply (classicalEquiv a).injective
    funext i
    simpa [hf,i.isLt] using congrFun h' (Fin.castLE h.le i)
  · intro x hx
    rw [he]
    exact Finset.sum_nonneg fun i _ => hx i
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      constructor
      · intro i
        change 0 ≤ C (g x) i
        rw [hg,hf]
        split_ifs
        · exact hx _
        · exact le_rfl
      · rw [he,hg]
        exact Finset.sum_eq_zero fun i hi => by
          rw [hf,dif_neg (not_lt.mpr (Finset.mem_filter.mp hi).2)]
    · rintro ⟨hy,hy'⟩
      rw [he] at hy'
      let v : Fin a → ℝ := fun i => C y (Fin.castLE h.le i)
      refine ⟨(classicalEquiv a).symm v,?_,?_⟩
      · rw [classical_mem_cone,LinearEquiv.apply_symm_apply]
        exact fun i => hy _
      apply C.injective
      rw [hg,LinearEquiv.apply_symm_apply]
      funext i
      rw [hf]
      split_ifs with hi
      · rfl
      · exact ((Finset.sum_eq_zero_iff_of_nonneg (f := C y) (fun j _ => hy j)).mp
          hy' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt hi⟩)).symm
  · let i : Fin b := ⟨a,h⟩
    refine ⟨C.symm (Pi.single i 1),?_,?_⟩
    · change ∀ j, 0 ≤ C (C.symm (Pi.single i 1)) j
      rw [C.apply_symm_apply]
      intro j
      simp [Pi.single_apply]; split <;> norm_num
    · rw [he,C.apply_symm_apply]
      simp [Pi.single_apply,J,i]

def faces (n : ℕ) : ProperFace (family n) (family (n+1)) :=
  inclusion (by nlinarith [Nat.zero_le n] : n^2 < (n+1)^2)

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Bit := classicalSystem 4
abbrev Joint := classicalSystem (4 * 4)
abbrev L := classicalTables 4 4

def atom {n : ℕ} (i : Fin n) : (classicalSystem n).Space :=
  (classicalEquiv n).symm (Pi.single i 1)

theorem atom_entry {n : ℕ} (i j : Fin n) :
    classicalEquiv n (atom i) j = if j = i then 1 else 0 := by
  simp [atom, Pi.single_apply]

theorem atom_mem {n : ℕ} (i : Fin n) : atom i ∈ (classicalSystem n).cone := by
  rw [classical_mem_cone]
  intro j; rw [atom_entry]; split <;> norm_num

theorem atom_weight {n : ℕ} (i : Fin n) : (Apart.mass n).total (atom i) = 1 := by
  simp [Apart.mass_apply,atom_entry]

theorem expand {n : ℕ} (x : (classicalSystem n).Space) :
    x = ∑ i, classicalEquiv n x i • atom i := by
  apply (classicalEquiv n).injective
  funext j
  simp [Finset.sum_apply,atom_entry]

def tail : Bit.Space →ₗ[ℝ] V :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun i : Fin 3 => Apart.read i.succ)

def simple : Set V := tail '' Apart.base (Apart.mass 4)

theorem tail_apply (x : Bit.Space) (i : Fin 3) : tail x i = classicalEquiv 4 x i.succ := rfl

theorem vertex (i : Fin 4) : tail (atom i) ∈ simple :=
  ⟨_,⟨atom_mem i,atom_weight i⟩,rfl⟩

def chart : WeightedChart Bit simple where
  coords := (Apart.mass 4).total.prod tail
  faithful := by
    intro x _ y _ h
    have ht : (Apart.mass 4).total x = (Apart.mass 4).total y := congrArg Prod.fst h
    have he : tail x = tail y := congrArg Prod.snd h
    have hs (i : Fin 3) : classicalEquiv 4 x i.succ = classicalEquiv 4 y i.succ :=
      congrArg (fun z : V => z i) he
    apply (classicalEquiv 4).injective
    funext i
    refine Fin.cases ?_ hs i
    rw [Apart.mass_apply,Apart.mass_apply,Fin.sum_univ_succ,Fin.sum_univ_succ] at ht
    simp only [hs] at ht
    exact add_right_cancel ht
  image := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      by_cases hz : x = 0
      · exact ⟨0,le_rfl,_,vertex 0,by rw [hz,map_zero,zero_smul]⟩
      obtain ⟨y,hy,he⟩ := Apart.normalize (Apart.mass 4) hx hz
      refine ⟨_,((Apart.mass 4).pos x hx hz).le,_,⟨y,hy,rfl⟩,?_⟩
      exact (congrArg _ he).trans (by rw [map_smul]; simp [hy.2])
    · rintro ⟨r,hr,_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨r • x,Bit.scale hx.1 r hr,by rw [map_smul]; simp [hx.2]⟩

theorem not_unique : ¬ BitAxioms.SureYesIsUnique simple := by
  intro hu
  let g := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  have hv (i : Fin 4) : g (tail (atom i)) = if (1 : Fin 4) = i then 1 else 0 :=
    atom_entry i 1
  have valid : ∀ v ∈ simple, 0 ≤ (-g) v + 1 ∧ (-g) v + 1 ≤ 1 := by
    rintro _ ⟨x,⟨hx,ht⟩,rfl⟩
    rw [Apart.mass_apply] at ht
    have h1 : g (tail x) ≤ 1 := (Finset.single_le_sum (f := classicalEquiv 4 x)
      (fun j _ => hx j) (Finset.mem_univ 1)).trans_eq ht
    have h0 : 0 ≤ g (tail x) := hx 1
    rw [neg_apply]; constructor <;> linarith
  have eq := hu (-g) 1 valid ⟨_,vertex 1,by simp [hv]⟩ _ (vertex 0) _ (vertex 2)
    (by norm_num [hv]) (by norm_num [hv]; decide)
  have hh := congrArg (fun z : V => z 1) eq
  norm_num [tail_apply,atom_entry] at hh; exact absurd hh (by decide)

/-- The number of allowed vertices of a classical face is the dimension
of the smaller system's weighted span. -/
theorem face_card (D : ProperFace Bit Joint) :
    (Finset.univ.filter fun k => D.effect (atom k) = 0).card = 4 := by
  classical
  let s := Finset.univ.filter fun k => D.effect (atom k) = 0
  let R : Bit.Space →ₗ[ℝ] (s → ℝ) :=
    LinearMap.pi fun k => Apart.read k.val ∘ₗ D.embed
  have hz (x) (hx : x ∈ Bit.cone) (k) (hk : k ∉ s) :
      classicalEquiv _ (D.embed x) k = 0 := by
    obtain ⟨h1,h2⟩ := D.face.subset (mem_image_of_mem _ hx)
    conv_lhs at h2 => rw [expand (D.embed x), map_sum]
    simp only [map_smul,smul_eq_mul] at h2
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (show 0 ≤ classicalEquiv _ (D.embed x) i from h1 i)
        (D.nonneg _ (atom_mem i)))).mp h2 k (Finset.mem_univ _)
    exact (mul_eq_zero.mp h).resolve_right (by simpa [s] using hk)
  have hi : Function.Injective R := by
    apply System.injective
    intro x hx y hy he
    apply D.faithful hx hy
    apply (classicalEquiv _).injective
    funext k
    by_cases hk : k ∈ s
    · exact congrFun he ⟨k,hk⟩
    · rw [hz x hx k hk,hz y hy k hk]
  have hs : Function.Surjective R := by
    have lift (k : s) : ∃ x, D.embed x = atom k.val := by
      obtain ⟨x,_,he⟩ := D.face.symm.subset ⟨atom_mem k.val,(Finset.mem_filter.mp k.property).2⟩
      exact ⟨x,he⟩
    choose a ha using lift
    intro y
    refine ⟨∑ k, y k • a k,?_⟩
    funext l
    change classicalEquiv _ (D.embed _) l.val = y l
    simp [map_sum,ha,Finset.sum_apply,atom_entry]
  have he := (LinearEquiv.ofBijective R ⟨hi,hs⟩).finrank_eq
  rw [(classicalEquiv 4).finrank_eq] at he
  simpa [Module.finrank_fintype_fun_eq_card] using he.symm

theorem endpoint (e : V →ᵃ[ℝ] ℝ) (h : ∀ a ∈ simple, 0 ≤ e a)
    (hz : ∃ a ∈ simple, e a = 0) : ∃ i : Fin 4, e (tail (atom i)) = 0 := by
  obtain ⟨_,⟨x,⟨hx,ht⟩,rfl⟩,he⟩ := hz
  have hf (i : Fin 4) : homog chart e (atom i) = e (tail (atom i)) :=
    homog_unit _ _ (by simp [chart,atom_weight])
  have h0 : homog chart e x = 0 := (homog_unit _ _ (by simp [chart,ht])).trans he
  conv_lhs at h0 => rw [expand x,map_sum]
  simp only [map_smul,hf,smul_eq_mul] at h0
  obtain ⟨i,hi⟩ : ∃ i, classicalEquiv 4 x i ≠ 0 := by
    by_contra! hn
    rw [Apart.mass_apply] at ht
    simp [hn] at ht
  exact ⟨i,(mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (show 0 ≤ classicalEquiv 4 x j from hx j)
      (h _ (vertex j)))).mp h0 i (Finset.mem_univ _))).resolve_left hi⟩

theorem agree {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    x * (1-y) + (1-x) * y = 0 ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hy.2))
    (mul_nonneg (sub_nonneg.mpr hx.2) hy.1), mul_eq_zero,mul_eq_zero,
    sub_eq_zero,sub_eq_zero]
  grind
end
end Theory.CountFaces

namespace Theory.CountFaces
open StateCount PairTables Set
open scoped TensorProduct
noncomputable section

theorem joint_atom (i j : Fin 4) :
    L.table (atom (finProdFinEquiv (i,j))) = atom i ⊗ₜ[ℝ] atom j := by
  apply Products.slice_ext
  apply LinearMap.ext
  intro e
  have he : e = ∑ k, e (atom k) • Apart.read k := by
    apply LinearMap.ext
    intro x
    conv_lhs => rw [expand x]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [he,map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,map_smul]
  congr 1
  apply (classicalEquiv 4).injective
  funext l
  change classicalEquiv 4 (Products.slice ((Apart.classicalTomography 4 4).table
    (atom (finProdFinEquiv (i,j)))) (Apart.read k)) l = _
  rw [Apart.classical_slice, Products.slice_product,map_smul,Pi.smul_apply,smul_eq_mul]
  change _ = classicalEquiv 4 (atom i) k * _
  simp [atom_entry,Prod.mk.injEq]
  split_ifs <;> grind

theorem product_reading (i j : Fin 4) (e f : V →ᵃ[ℝ] ℝ) :
    pairOdds chart L (atom (finProdFinEquiv (i,j))) e f =
      e (tail (atom i)) * f (tail (atom j)) :=
  pairOdds_product chart L (by simp [chart,atom_weight]) (by simp [chart,atom_weight])
    (joint_atom i j) e f

theorem positive : LocalOddsNonneg chart L := by
  intro z hz e f he hf
  rw [pairOdds_apply,expand z,map_sum,map_sum]
  apply Finset.sum_nonneg
  intro k _
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := 4) (n := 4)).surjective k
  rw [map_smul,map_smul,smul_eq_mul,← pairOdds_apply,product_reading]
  exact mul_nonneg (hz _) (mul_nonneg (he _ (vertex i)).1 (hf _ (vertex j)).1)

/-- Even allowing an arbitrary binary test, the required face does not
exist. With p deterministic yes vertices and q deterministic no vertices
the agreement face has p²+q² vertices. Both counts are positive. -/
theorem no_agreement_face : ¬ Nonempty (PairFaceIsBit chart L) := by
  classical
  rintro ⟨D⟩
  let t := fun i : Fin 4 => D.test (tail (atom i))
  let Z := Finset.univ.filter fun i => t i = 0
  let Y := Finset.univ.filter fun i => t i = 1
  obtain ⟨i,hi⟩ := endpoint D.test (fun _ ha => (D.valid _ ha).1) D.no
  obtain ⟨j,hj⟩ := endpoint (AffineMap.const ℝ V (1 : ℝ) - D.test)
    (fun _ ha => sub_nonneg.mpr (D.valid _ ha).2)
    ⟨_,D.pure.1,sub_eq_zero.mpr D.yes.symm⟩
  have hz : 0 < Z.card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hy : 0 < Y.card := Finset.card_pos.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sub_eq_zero.mp hj).symm⟩⟩
  have hd : Disjoint (Z ×ˢ Z) (Y ×ˢ Y) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩
    simp [Z,Y]
    grind
  let f := (finProdFinEquiv (m := 4) (n := 4))
  have eq : (Finset.univ.filter fun k => D.face.effect (atom k) = 0) =
      ((Z ×ˢ Z) ∪ (Y ×ˢ Y)).map f.toEmbedding := by
    ext k
    obtain ⟨⟨a,b⟩,rfl⟩ := f.surjective k
    rw [Finset.mem_filter,D.mismatch,product_reading,product_reading]
    change _ ∧ t a * (1-t b) + (1-t a) * t b = 0 ↔ _
    rw [agree (D.valid _ (vertex a)) (D.valid _ (vertex b))]
    simp [Z,Y,f,t]
  have hc := face_card D.face
  rw [eq,Finset.card_map,Finset.card_union_of_disjoint hd,
    Finset.card_product,Finset.card_product] at hc
  have hz' : Z.card < 2 := by nlinarith
  have hy' : Y.card < 2 := by nlinarith
  rw [show Z.card = 1 by omega,show Y.card = 1 by omega] at hc
  contradiction

theorem consecutive_faces_insufficient :
    (∀ n, Nonempty (ProperFace (family n) (family (n+1)))) ∧
    (∀ n, StateCount.K family n = n^2) ∧
    ∃ T : ∀ a b, LocalTables (family a) (family b) (family (a*b)),
      LocalOddsNonneg chart (T 2 2) ∧ ¬ BitAxioms.SureYesIsUnique simple ∧
      ¬ Nonempty (PairFaceIsBit chart (T 2 2)) :=
  ⟨fun n => ⟨faces n⟩,count,tables,positive,not_unique,no_agreement_face⟩
end
end Theory.CountFaces
