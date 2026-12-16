import FromAxioms.PairCenter

/-!
# Classical swap and controlled negation

A local flip preserves a two-outcome face. Extend that change to the
three-outcome face excluding 00. Linearity and uniqueness of the state
with certain outcome 00 determine the other two products.
-/

namespace FromAxioms.SwapCnot
open Matrix ThreeDimensions Turns TwoBits PairCenter Set
noncomputable section

local notation "p" => pole 2
local notation "V" => Coord 2 → ℝ
local notation "M" => Matrix (Coord 2) (Coord 2) ℝ

def prodState (a b : V) : Pair 2 := (a,b,vecMulVec a b)

theorem sure00_unique {S : Set (Pair 2)} (hn : Nonneg S) {w : Pair 2}
    (hw : w ∈ S) (h : weight w p p = 4) : w = prodState p p := by
  have hp : p ⬝ᵥ p = 1 := pole_dotProduct_pole
  have hm : (-p) ⬝ᵥ (-p) = 1 := by simp [hp]
  have h1 := hn w hw p (-p) hp hm
  have h2 := hn w hw (-p) p hm hp
  have h3 := hn w hw (-p) (-p) hm hm
  simp only [weight, neg_dotProduct, mulVec_neg, dotProduct_neg] at h1 h2 h3 h
  have hh : w ∈ sharedBit S := mem_sharedBit_iff.mpr ⟨hw, by linarith, by linarith⟩
  obtain ⟨hx,hy,_,ht⟩ := sharedBit_facts hn hh
  have he : p ⬝ᵥ w.1 = 1 := by linarith
  rw [he, one_smul] at hx hy
  refine Prod.ext hx (Prod.ext hy ?_)
  have hc (b : V) (hb : b ⬝ᵥ b = 1) : w.2.2 *ᵥ b = (p ⬝ᵥ b) • p := by
    have heq : w.1 + w.2.2 *ᵥ b = (1 + b ⬝ᵥ p) • p := by
      apply eq_smul_of_unit_bound p _ _ hp
      · rw [dotProduct_add, he, dotProduct_mulVec_swap, ht]
      · intro a ha
        have hh := hn w hw a b ha hb
        rw [weight, hy] at hh
        rw [dotProduct_add]
        linarith
    rw [hx, add_smul, one_smul, dotProduct_comm b] at heq
    exact add_left_cancel heq
  ext i j
  have hcol := congrFun (hc (Pi.single j 1) (by simp)) i
  simpa [prodState, vecMulVec_apply, mul_comm] using hcol

variable {S : Set (Pair 2)} {G : Set (Pair 2 →ₗ[ℝ] Pair 2)}

def never00 (S : Set (Pair 2)) := {w ∈ S | weight w p p = 0}
def twoFace (S : Set (Pair 2)) (a : V) := {w ∈ never00 S | weight w a (-p) = 0}

/-- The extension part of the subspace conditions only for the two faces used below.
The change must agree on the entire smaller face, including its mixtures. -/
def Extends (S : Set (Pair 2)) (G : Set (Pair 2 →ₗ[ℝ] Pair 2)) : Prop :=
  ∀ a, (a = p ∨ a = -p) → ∀ h ∈ G, h '' twoFace S a = twoFace S a →
    ∃ g ∈ G, MapsTo g (never00 S) (never00 S) ∧ EqOn g h (twoFace S a)

local notation "aa" => prodState p p
local notation "ab" => prodState p (-p)
local notation "ba" => prodState (-p) p
local notation "bb" => prodState (-p) (-p)

theorem products_sum : aa + ab + ba + bb = 0 := by
  ext <;> simp [prodState]

theorem fixes_00 (hn : Nonneg S) (hp : Products S) {g : Pair 2 →ₗ[ℝ] Pair 2}
    (hg : g '' S = S) (hm : MapsTo g (never00 S) (never00 S)) : g aa = aa := by
  have h0 : p ∈ unitBall 2 := pole_dotProduct_pole.le
  have h1 : -p ∈ unitBall 2 := by simp [unitBall, pole_dotProduct_pole]
  have h01 := (hm (show ab ∈ never00 S from ⟨hp _ h0 _ h1, by
    norm_num [prodState, weight, Matrix.neg_mulVec, vecMulVec_mulVec, pole_dotProduct_pole]⟩)).2
  have h10 := (hm (show ba ∈ never00 S from ⟨hp _ h1 _ h0, by
    norm_num [prodState, weight, Matrix.neg_mulVec, vecMulVec_mulVec, pole_dotProduct_pole]⟩)).2
  have h11 := (hm (show bb ∈ never00 S from ⟨hp _ h1 _ h1, by
    norm_num [prodState, weight, Matrix.neg_mulVec, vecMulVec_mulVec, pole_dotProduct_pole]⟩)).2
  apply sure00_unique hn (hg.subset ⟨aa, hp _ h0 _ h0, rfl⟩)
  have hs := congrArg (fun w => weight (g w) p p) products_sum
  simp only [weight, map_add, map_zero, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
    Prod.snd_zero, Matrix.add_mulVec, Matrix.zero_mulVec, dotProduct_add,
    dotProduct_zero] at hs h01 h10 h11 ⊢
  linarith


theorem product_turn (A B : M) (a b : V) :
    localPair A B (prodState a b) = prodState (A *ᵥ a) (B *ᵥ b) := by
  simp [localPair, prodState, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem weight_turn (A B : M) (w : Pair 2) (a b : V) :
    weight (localPair A B w) a b = weight w (Aᵀ *ᵥ a) (Bᵀ *ᵥ b) := by
  have h (T : M) (u v : V) : u ⬝ᵥ (T *ᵥ v) = (Tᵀ *ᵥ u) ⬝ᵥ v := by
    rw [dotProduct_mulVec_swap, dotProduct_comm]
  simp only [weight, localPair, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h A a w.1, h B b w.2.1, h A a]

theorem twoFace_image {A B : M} {a : V} (ha : A ∈ rotationsThree)
    (hb : B ∈ rotationsThree) (h1 : A *ᵥ p = a) (h2 : A *ᵥ a = p)
    (h3 : B *ᵥ p = -p) (hS : localPair A B '' S = S) :
    localPair A B '' twoFace S a = twoFace S a := by
  have inv (R : M) (hr : R ∈ rotationsThree) (x : V) :
      Rᵀ *ᵥ (R *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, rotations_bitGroup.orthogonal R hr, one_mulVec]
  have e1 := inv A ha p
  have e2 := inv A ha a
  have e3 := inv B hb p
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  have e4 : Bᵀ *ᵥ p = -p := by rw [mulVec_neg] at e3; exact neg_eq_iff_eq_neg.mp e3
  apply Subset.antisymm
  · rintro _ ⟨w,⟨⟨hw,hp⟩,hq⟩,rfl⟩
    exact ⟨⟨hS.subset ⟨w,hw,rfl⟩, by rw [weight_turn, e2, e4, hq]⟩,
      by rw [weight_turn, e1, e3, hp]⟩
  rintro w ⟨⟨hw,hp⟩,hq⟩
  obtain ⟨v,hv,rfl⟩ := hS.symm.subset hw
  rw [weight_turn, e2, e4] at hp
  rw [weight_turn, e1, e3] at hq
  exact ⟨v,⟨⟨hv,hq⟩,hp⟩,rfl⟩

/-- Classical swap and controlled negation on the four distinguishable
products, without assuming that these gates are available. -/
theorem swapAndCnot_of_extension (hn : Nonneg S) (hp : Products S)
    (hg : ∀ g ∈ G, g '' S = S)
    (hl : ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree, localPair A B ∈ G)
    (he : Extends S G) : PairLength.SwapAndCnot G := by
  have h0 : p ∈ unitBall 2 := pole_dotProduct_pole.le
  have h1 : -p ∈ unitBall 2 := by simp [unitBall, pole_dotProduct_pole]
  obtain ⟨F,hF,hf⟩ := rotations_transitiveRotations.transitive p (-p) pole_dotProduct_pole
    (by simp [pole_dotProduct_pole])
  have hf' : F *ᵥ (-p) = p := by rw [mulVec_neg, hf, neg_neg]
  have hs (g : Pair 2 →ₗ[ℝ] Pair 2) : g aa + g ab + g ba + g bb = 0 := by
    rw [← map_add, ← map_add, ← map_add, products_sum, map_zero]
  have hba : ba ∈ never00 S := ⟨hp _ h1 _ h0, by
    norm_num [prodState, weight, Matrix.neg_mulVec, vecMulVec_mulVec, pole_dotProduct_pole]⟩
  constructor
  · have hm := hl F hF F hF
    obtain ⟨g,hg',hk,ha⟩ := he (-p) (Or.inr rfl) _ hm
      (twoFace_image hF hF hf hf' hf (hg _ hm))
    have e0 := fixes_00 hn hp (hg _ hg') hk
    have e1 : g ab = ba := by
      rw [ha (show ab ∈ twoFace S (-p) from ⟨⟨hp _ h0 _ h1, by
        norm_num [prodState, weight, neg_mulVec, vecMulVec_mulVec, pole_dotProduct_pole]⟩, by
        norm_num [prodState, weight, neg_mulVec, vecMulVec_mulVec, pole_dotProduct_pole]⟩),
        product_turn, hf, hf']
    have e2 : g ba = ab := by
      rw [ha (show ba ∈ twoFace S (-p) from ⟨hba, by
        norm_num [prodState, weight, neg_mulVec, vecMulVec_mulVec, pole_dotProduct_pole]⟩),
        product_turn, hf, hf']
    have e3 : g bb = bb := by
      have h := hs g
      rw [e0, e1, e2, add_right_comm aa] at h
      exact add_left_cancel (h.trans products_sum.symm)
    refine ⟨g,hg',?_⟩
    rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp only [one_smul, neg_smul]
    exact e0
    exact e1
    exact e2
    exact e3
  · have hi := rotations_transitiveRotations.one_mem
    have hm := hl 1 hi F hF
    obtain ⟨g,hg',hk,ha⟩ := he p (Or.inl rfl) _ hm
      (twoFace_image hi hF (one_mulVec _) (one_mulVec _) hf (hg _ hm))
    have e0 := fixes_00 hn hp (hg _ hg') hk
    have e2 : g ba = bb := by
      rw [ha (show ba ∈ twoFace S p from ⟨hba, by
        norm_num [prodState, weight, neg_mulVec, vecMulVec_mulVec, pole_dotProduct_pole]⟩),
        product_turn, one_mulVec, hf]
    have e3 : g bb = ba := by
      rw [ha (show bb ∈ twoFace S p from ⟨⟨hp _ h1 _ h1, by
        norm_num [prodState, weight, neg_mulVec, vecMulVec_mulVec, pole_dotProduct_pole]⟩, by
        norm_num [prodState, weight, neg_mulVec, vecMulVec_mulVec, pole_dotProduct_pole]⟩),
        product_turn, one_mulVec, hf']
    have e1 : g ab = ab := by
      have h := hs g
      rw [e0, e2, e3, add_right_comm (aa + g ab)] at h
      exact add_left_cancel (add_right_cancel (add_right_cancel (h.trans products_sum.symm)))
    refine ⟨g,hg',?_⟩
    rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp only [one_smul, neg_smul, one_mul, mul_one,
      neg_mul_neg]
    exact e0
    exact e1
    exact e2
    exact e3

end
end FromAxioms.SwapCnot
