import math.CycleWeights

/-!
# Block sums for the two permutation weights in a Haar trace

For a subset A, sum over pairs whose images of A agree, giving each pair
the relative sign on A. Two or more points moving out of A force cancellation
by conjugating one permutation. One point moving out joins two cycles in
each permutation. The remaining permutations split into two independent blocks.
-/
namespace Theory.PairBlocks
open Equiv Equiv.Perm Finset CycleWeights
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] (A : Finset X)
variable (D : Type) [Fintype D] [DecidableEq D]

abbrev Outside := {x : X // x ∉ A}
abbrev Block := Perm ↥A × Perm (Outside A)
abbrev liftBlock : Block A →* Perm X := subtypeCongrHom (· ∈ A)

omit [Fintype X] in
theorem block_mem (t : Block A) (x : X) : liftBlock A t x ∈ A ↔ x ∈ A := by
  rw [liftBlock,subtypeCongrHom_apply]
  by_cases hx : x ∈ A
  · rw [subtypeCongr.left_apply _ _ hx]
    exact iff_of_true (t.1 ⟨x,hx⟩).property hx
  · rw [subtypeCongr.right_apply _ _ hx]
    exact iff_of_false (t.2 ⟨x,hx⟩).property hx

omit [Fintype X] in
theorem block_exists (σ : Perm X) (h : ∀ x, σ x ∈ A ↔ x ∈ A) :
    ∃ t : Block A, liftBlock A t = σ := by
  refine ⟨(σ.subtypePerm (p := (· ∈ A)) h,
    σ.subtypePerm (p := (· ∉ A)) fun x => not_congr (h x)), ?_⟩
  ext x
  rw [liftBlock,subtypeCongrHom_apply]
  by_cases hx : x ∈ A
  · rw [subtypeCongr.left_apply _ _ hx]; rfl
  · rw [subtypeCongr.right_apply _ _ hx]; rfl

def kernel (σ : Perm X) : ℂ :=
  ∑ t : Block A, sgn t.1 * weight D (σ * liftBlock A t)

theorem translate (σ : Perm X) (t : Block A) :
    kernel A D (σ * liftBlock A t) = sgn t.1 * kernel A D σ := by
  unfold kernel
  rw [← Equiv.sum_comp (Equiv.mulLeft t⁻¹), mul_sum]
  refine sum_congr rfl fun u _ => ?_
  change sgn (t⁻¹ * u).1 * weight D (σ * liftBlock A t * liftBlock A (t⁻¹ * u)) = _
  rw [mul_assoc, ← map_mul, mul_inv_cancel_left]
  simp [mul_assoc]

theorem diagonal : kernel A D 1 =
    factors (Fintype.card D) true A.card *
    factors (Fintype.card D) false (Fintype.card X - A.card) := by
  have hc : Fintype.card (Outside A) = Fintype.card X - A.card := by
    unfold Outside; rw [Fintype.card_subtype_compl]; simp
  rw [← hc, ← total D (X := Outside A), ← Fintype.card_coe A, ← total D (X := ↥A),
    kernel, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  simp [liftBlock, Perm.subtypeCongr, relabel, CycleWeights.split, mul_assoc]

theorem cross (a : A) (b : Outside A) :
    (Fintype.card D : ℂ) * kernel A D (swap a.val b.val) = kernel A D 1 := by
  rw [kernel,kernel,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_left_comm, one_mul]
  congr 1
  let e := Equiv.sumCompl (· ∈ A)
  have sw : e.permCongr (swap (.inl a) (.inr b)) = swap a.val b.val := by
    ext x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [permCongr_apply, e.symm_apply_apply]
    exact (e.injective.swap_apply (.inl a) (.inr b) x).symm
  rw [← sw, liftBlock, subtypeCongrHom_apply, Perm.subtypeCongr,
    ← permCongr_mul, relabel, relabel]
  exact CycleWeights.join D _ _ _ _

omit [Fintype X] in
theorem transpose (a b : A) (c d : Outside A) :
    liftBlock A (swap a b,swap c d) = swap a.val b.val * swap c.val d.val := by
  ext x
  rw [liftBlock,subtypeCongrHom_apply,mul_apply]
  by_cases h : x ∈ A
  · rw [subtypeCongr.left_apply _ _ h,swap_apply_of_ne_of_ne
      (show x ≠ c.val from fun e => c.property (e ▸ h))
      (show x ≠ d.val from fun e => d.property (e ▸ h))]
    exact (Subtype.val_injective.swap_apply a b ⟨x,h⟩).symm
  · let y := swap c d ⟨x,h⟩
    rw [subtypeCongr.right_apply _ _ h, Subtype.val_injective.swap_apply c d ⟨x,h⟩]
    exact (swap_apply_of_ne_of_ne (show y.val ≠ a.val from fun e => hflip y e a.property)
      (show y.val ≠ b.val from fun e => hflip y e b.property)).symm
  where
    hflip (y : Outside A) {z : X} (e : y.val = z) (hz : z ∈ A) : False :=
      y.property (e.symm ▸ hz)

theorem cancel (σ : Perm X) (a b : A) (ha : σ a ∉ A) (hb : σ b ∉ A) (hne : a ≠ b) :
    kernel A D σ = 0 := by
  let c : Outside A := ⟨σ a,ha⟩
  let d : Outside A := ⟨σ b,hb⟩
  let u : Block A := (swap a b,1)
  let v : Block A := (1,swap c d)
  have hu : liftBlock A u = swap a.val b.val := by
    simpa [u,show Equiv.refl (Outside A) = (1 : Perm (Outside A)) by rfl,show Equiv.refl X = (1 : Perm X) by rfl] using transpose A a b c c
  have hv : liftBlock A v = swap (σ a) (σ b) := by
    simpa [v,c,d,show Equiv.refl ↥A = (1 : Perm ↥A) by rfl,show Equiv.refl X = (1 : Perm X) by rfl] using transpose A a a c d
  have he : σ * liftBlock A u = liftBlock A v * σ := by
    rw [hu,hv]
    ext x
    exact (σ.injective.swap_apply a.val b.val x).symm
  have hin : (liftBlock A v)⁻¹ = liftBlock A v := by rw [hv]; simp
  have neg : kernel A D σ = -kernel A D σ := by
    unfold kernel
    conv_lhs => rw [← Equiv.sum_comp ((Equiv.mulLeft u).trans (Equiv.mulRight v))]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    change sgn (u*t*v).1 * weight D (σ * liftBlock A (u*t*v)) = _
    rw [map_mul,map_mul,← mul_assoc,← mul_assoc,he,mul_assoc (liftBlock A v) σ,
      show liftBlock A v * (σ * liftBlock A t) * liftBlock A v =
        liftBlock A v * (σ * liftBlock A t) * (liftBlock A v)⁻¹ by rw [hin],conjugate]
    simp [u,v,sgn_transpose hne]
  linear_combination (norm := ring) neg / 2

abbrev Move := Option (↥A × Outside A)

def move : Move A → Perm X
  | none => 1
  | some (a,b) => swap a.val b.val

def gaps (σ : Perm X) := (A \ A.image σ, A.image σ \ A)

def ends : Move A → Finset X × Finset X
  | none => (∅,∅)
  | some (a,b) => ({a.val},{b.val})

omit [Fintype X] in
theorem gaps_move (m : Move A) : gaps A (move A m) = ends A m := by
  rcases m with _|⟨a,b⟩
  · simp [gaps,move,ends]
  have mem (x : X) : x ∈ A.image (move A (some (a,b))) ↔ swap a.val b.val x ∈ A := by
    simp [move,mem_image,swap_apply_eq_iff]
  have ha := a.property
  have hb := b.property
  apply Prod.ext <;> ext x <;>
    simp only [gaps, ends, mem_sdiff, mem, mem_singleton, swap_apply_def] <;> grind

omit [Fintype X] in
theorem same_gaps (σ τ : Perm X) :
    gaps A σ = gaps A τ ↔ ∃ t : Block A, σ = τ * liftBlock A t := by
  have pre (e : Perm X) (x : X) : x ∈ A.image e ↔ e⁻¹ x ∈ A := by
    rw [mem_image]
    constructor
    · rintro ⟨a,h,rfl⟩; simpa
    · exact fun h => ⟨_,h,e.apply_symm_apply _⟩
  constructor
  · intro h
    have im : A.image σ = A.image τ := by
      have ⟨h₁,h₂⟩ := Prod.mk.inj h
      ext x
      have := Finset.ext_iff.mp h₁ x
      have := Finset.ext_iff.mp h₂ x
      grind
    obtain ⟨t,ht⟩ := block_exists A (τ⁻¹ * σ) fun x => by
      rw [mul_apply,← pre,← im,pre]; simp
    exact ⟨t,by rw [ht,mul_inv_cancel_left]⟩
  · rintro ⟨t,rfl⟩
    have h : A.image (τ * liftBlock A t) = A.image τ := by
      ext x
      rw [pre,pre,mul_inv_rev,mul_apply,← map_inv,block_mem]
    simp only [gaps,h]

theorem support (σ : Perm X) (hne : kernel A D σ ≠ 0) :
    ∃ m : Move A, ∃ t : Block A, σ = move A m * liftBlock A t := by
  have small : (A.image σ \ A).card ≤ 1 := by
    by_contra! h
    obtain ⟨x,hx,y,hy,hne'⟩ := one_lt_card.mp h
    obtain ⟨hx,hxa⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hya⟩ := mem_sdiff.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact hne (cancel A D σ ⟨a,ha⟩ ⟨b,hb⟩ hxa hya
      fun e => hne' (congrArg σ (congrArg Subtype.val e)))
  have eq := card_sdiff_comm (card_image_of_injective A σ.injective)
  simp_rw [← same_gaps, gaps_move]
  rcases Nat.eq_zero_or_pos (A.image σ \ A).card with hz|hp
  · exact ⟨none,Prod.ext (card_eq_zero.mp (eq.symm.trans hz)) (card_eq_zero.mp hz)⟩
  obtain ⟨a,ha⟩ := card_eq_one.mp (eq.symm.trans (le_antisymm small hp))
  obtain ⟨b,hb⟩ := card_eq_one.mp (le_antisymm small hp)
  exact ⟨some (⟨a, (mem_sdiff.mp (ha.symm ▸ mem_singleton_self a : a ∈ A \ A.image σ)).1⟩,
    ⟨b, (mem_sdiff.mp (hb.symm ▸ mem_singleton_self b : b ∈ A.image σ \ A)).2⟩),Prod.ext ha hb⟩

omit [Fintype X] in
theorem unique : Function.Injective (fun p : Move A × Block A => move A p.1 * liftBlock A p.2) := by
  rintro ⟨m,t⟩ ⟨m',t'⟩ (h : move A m * liftBlock A t = move A m' * liftBlock A t')
  have eq : ends A m = ends A m' := by
    rw [← gaps_move,← gaps_move, ← (same_gaps A _ _).mpr ⟨t,rfl⟩,h]
    exact (same_gaps A _ _).mpr ⟨t',rfl⟩
  have he : m = m' := by
    rcases m with _|⟨a,b⟩ <;> rcases m' with _|⟨c,d⟩
    · rfl
    · exact absurd (congrArg Prod.fst eq).symm (Finset.singleton_ne_empty c.val)
    · exact absurd (congrArg Prod.fst eq) (Finset.singleton_ne_empty a.val)
    · simp [ends] at eq ⊢
      exact ⟨eq.1,Subtype.ext eq.2⟩
  subst m'
  exact Prod.ext rfl (subtypeCongrHom_injective (· ∈ A) (mul_left_cancel h))

variable (M I : Type) [Fintype M] [Fintype I] [DecidableEq M] [DecidableEq I]

theorem convolution :
    (∑ σ : Perm X, weight I σ * kernel A M σ) =
      ∑ m : Move A, kernel A I (move A m) * kernel A M (move A m) := by
  let f := fun p : Move A × Block A => move A p.1 * liftBlock A p.2
  have h := sum_subset (subset_univ (univ.image f)) (f := fun σ =>
    weight I σ * kernel A M σ) (by
      intro σ _ hs
      by_cases hz : kernel A M σ = 0
      · rw [hz, mul_zero]
      obtain ⟨m,t,ht⟩ := support A M σ hz
      exact (hs (mem_image.mpr ⟨(m,t),mem_univ _,ht.symm⟩)).elim)
  rw [← h,sum_image (unique A).injOn,Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  conv_rhs => lhs; unfold kernel
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  dsimp only
  rw [translate]
  ring

def blockFactor (d q j : ℕ) := factors d true j * factors d false (q - j)

theorem evaluate [Nonempty M] [Nonempty I] :
    (∑ σ : Perm X, weight I σ * kernel A M σ) =
      blockFactor (Fintype.card M) (Fintype.card X) A.card *
      blockFactor (Fintype.card I) (Fintype.card X) A.card *
      (1 + (A.card:ℂ) * (Fintype.card X - A.card : ℕ) /
        ((Fintype.card M:ℂ) * Fintype.card I)) := by
  have hc : Fintype.card (Outside A) = Fintype.card X - A.card := by
    unfold Outside; rw [Fintype.card_subtype_compl]; simp
  have eq (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (a : A) (b : Outside A) :
      kernel A J (move A (some (a,b))) = kernel A J 1 / (Fintype.card J : ℂ) := by
    rw [eq_div_iff (by exact_mod_cast Fintype.card_ne_zero),mul_comm]
    exact cross A J a b
  rw [convolution,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [eq, sum_const,card_univ,Fintype.card_coe,hc,nsmul_eq_mul,
    show move A none = 1 from rfl,diagonal,blockFactor]
  ring

end
end Theory.PairBlocks
