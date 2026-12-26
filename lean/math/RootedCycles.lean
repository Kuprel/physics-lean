import math.PairBlocks

/-!
# Isolating the long cycle

In the alternating sum of signed restrictions to invariant subsets avoiding
the root, every orbit away from the root can be added or removed. The two
terms have opposite signs. For a transitive permutation only the empty
subset remains. Averaging over the long cycles then evaluates a trace count.
-/
namespace Theory.RootedCycles
open Equiv Equiv.Perm Finset CycleWeights PairBlocks
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] (σ : Perm X) (A : Finset X)

def keeps := ∀ x, σ x ∈ A ↔ x ∈ A

instance : Decidable (keeps σ A) := inferInstanceAs (Decidable (∀ x, σ x ∈ A ↔ x ∈ A))

def part (h : keeps σ A) : Perm X :=
  ofSubtype (σ.subtypePerm (p := (· ∈ A)) h)

omit [Fintype X] in
theorem part_apply (h : keeps σ A) (x : X) : part σ A h x = if x ∈ A then σ x else x := by
  unfold part
  split
  · next h => rw [ofSubtype_apply_of_mem _ h]; rfl
  · next h => rw [ofSubtype_apply_of_not_mem _ h]

def mark : ℂ := if h : keeps σ A then sgn (part σ A h) else 0

theorem mark_block (t : Block A) : mark (liftBlock A t) A = sgn t.1 := by
  rw [mark,dite_eq_left (show keeps (liftBlock A t) A from block_mem A t)]
  have e : (liftBlock A t).subtypePerm (p := (· ∈ A)) (block_mem A t) = t.1 := by
    ext x
    simp
  simp only [part,e,sgn,sign_ofSubtype]

theorem mark_empty : mark σ ∅ = 1 := by
  have h : keeps σ ∅ := by simp [keeps]
  have e : part σ ∅ h = 1 := by ext; simp [part_apply]
  rw [mark,dite_eq_left h,e,sgn_one]

omit [DecidableEq X] in
theorem constant_on (h : keeps σ A) {x y : X} (hy : σ.SameCycle x y) :
    x ∈ A ↔ y ∈ A := by
  obtain ⟨n, rfl⟩ := hy.exists_nat_pow_eq
  clear hy
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply,h,ih]

def orbit (x : X) := univ.filter (σ.SameCycle x)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem mem_orbit (x y : X) : y ∈ orbit σ x ↔ σ.SameCycle x y := by simp [orbit]

theorem orbit_sgn (x : X) :
    sgn (σ.cycleOf x) = -(-1:ℂ)^(orbit σ x).card := by
  by_cases h : σ x = x
  · have e : orbit σ x = {x} := by
      ext y
      rw [mem_orbit,mem_singleton]
      exact ⟨fun k => (k.eq_of_left h).symm, fun e => e.symm.sameCycle _⟩
    rw [(cycleOf_eq_one_iff σ).mpr h,sgn_one,e,card_singleton]; norm_num
  · have e : (σ.cycleOf x).supportFinset = orbit σ x := by
      ext y
      rw [mem_supportFinset_cycleOf_iff,mem_orbit,mem_supportFinset_iff]; simp [h]
    simp [sgn,(isCycle_cycleOf σ h).sign,e]

def term := (-1:ℂ)^A.card * mark σ A

theorem insert_orbit (x : X) (h : keeps σ A) (hx : x ∉ A) :
    term σ (A ∪ orbit σ x) = -term σ A := by
  have disj : _root_.Disjoint A (orbit σ x) := disjoint_left.mpr fun y ha hy =>
    hx ((constant_on σ A h (by simpa using hy : σ.SameCycle x y)).mpr ha)
  have hu : keeps σ (A ∪ orbit σ x) := fun y => by
    simp [sameCycle_apply_right, h y]
  have e : part σ (A ∪ orbit σ x) hu = σ.cycleOf x * part σ A h := by
    ext y
    rw [mul_apply, part_apply,part_apply,cycleOf_apply]
    by_cases hy : y ∈ A
    · have ne : ¬ σ.SameCycle x y := fun he => hx ((constant_on σ A h he).mpr hy)
      simp [hy,sameCycle_apply_right,ne]
    · simp [hy]
  rw [term,term,mark,mark,dite_eq_left hu,dite_eq_left h,e,sgn_mul,orbit_sgn,
    card_union_of_disjoint disj,pow_add]
  have ep : (-1:ℂ)^(orbit σ x).card * (-1)^(orbit σ x).card = 1 := by
    rw [← mul_pow]; simp
  linear_combination -((-1:ℂ)^A.card * sgn (part σ A h)) * ep

def rooted (r : X) := ∑ A ∈ (univ.erase r).powerset, term σ A

theorem rooted_yes (r : X) (h : ∀ x, σ.SameCycle r x) : rooted σ r = 1 := by
  have ne (B : Finset X) : B ∈ (univ.erase r).powerset ↔ r ∉ B := by simp [subset_erase]
  unfold rooted
  rw [sum_eq_single ∅,term,mark_empty,card_empty,pow_zero,one_mul]
  · intro B hb hn
    have bad : ¬ keeps σ B := by
      intro hs
      obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr hn
      exact (ne B).mp hb ((constant_on σ B hs (h y)).mpr hy)
    simp [term,mark,bad]
  · simp

theorem rooted_no (r x : X) (h : ¬σ.SameCycle r x) : rooted σ r = 0 := by
  let S := (univ.erase r).powerset.filter (keeps σ)
  have mem (B : Finset X) : B ∈ S ↔ r ∉ B ∧ keeps σ B := by simp [S,subset_erase]
  have e : rooted σ r = ∑ B ∈ S, term σ B := by
    symm
    apply sum_subset (filter_subset _ _)
    intro B hb hn
    have bad : ¬ keeps σ B := fun hh => hn (mem_filter.mpr ⟨hb,hh⟩)
    simp [term,mark,bad]
  have p (B : Finset X) (hb : B ∈ S) :
      B ∪ orbit σ x ∈ S := by
    obtain ⟨hr,hs⟩ := (mem B).mp hb
    rw [mem]
    exact ⟨by simp [hr,show ¬ σ.SameCycle x r from fun he => h he.symm],
      fun y => by simp [hs y,sameCycle_apply_right]⟩
  rw [e,← sum_filter_add_sum_filter_not S (fun B => x ∈ B),
    add_eq_zero_iff_eq_neg,← sum_neg_distrib]
  symm
  refine sum_bij' (fun B _ => B ∪ orbit σ x) (fun B _ => B \ orbit σ x) ?_ ?_ ?_ ?_ ?_
  · intro B hb
    exact mem_filter.mpr ⟨p B (mem_filter.mp hb).1,by simp [SameCycle.rfl]⟩
  · intro B hb
    obtain ⟨hr,hs⟩ := (mem B).mp (mem_filter.mp hb).1
    rw [mem_filter,mem]
    exact ⟨⟨by simp [hr], fun y => by simp [hs y,sameCycle_apply_right]⟩,by simp [SameCycle.rfl]⟩
  · intro B hb
    obtain ⟨hb,hx⟩ := mem_filter.mp hb
    have hs := ((mem B).mp hb).2
    ext y
    have ne : σ.SameCycle x y → y ∉ B := fun he hy => hx ((constant_on σ B hs he).mpr hy)
    simp only [mem_sdiff,mem_union,mem_orbit]
    tauto
  · intro B hb
    obtain ⟨hb,hx⟩ := mem_filter.mp hb
    have hs := ((mem B).mp hb).2
    ext y
    have sub : σ.SameCycle x y → y ∈ B := fun he => (constant_on σ B hs he).mp hx
    simp only [mem_sdiff,mem_union,mem_orbit]
    tauto
  · intro B hb
    obtain ⟨hb,hx⟩ := mem_filter.mp hb
    exact (insert_orbit σ B x ((mem B).mp hb).2 hx).symm

theorem rooted_iff {k : ℕ} (π : Perm (Fin (k+2))) :
    rooted π 0 = if π.cycleType = {k+2} then 1 else 0 := by
  split
  · next h =>
    obtain ⟨e,rfl⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr
      (cycleType_finRotate.trans h.symm))
    apply rooted_yes
    intro x
    rw [sameCycle_conj]
    exact isCycle_finRotate.sameCycle (mem_supportFinset_iff.mp (by rw [supportFinset_finRotate]; simp))
      (mem_supportFinset_iff.mp (by rw [supportFinset_finRotate]; simp))
  · next h =>
    by_cases all : ∀ x, π.SameCycle 0 x
    · have nz : π 0 ≠ 0 := fun h0 =>
        zero_ne_one ((all 1).eq_of_left h0)
      have c : π.IsCycle := ⟨0,nz,fun y _ => all y⟩
      have su : π.supportFinset = univ := by
        ext y
        simp only [mem_supportFinset_iff,mem_univ,iff_true]
        exact fun e => nz ((all y).apply_eq_self_iff.mpr e)
      exact (h (by rw [c.cycleType,su,card_univ,Fintype.card_fin])).elim
    · push Not at all
      obtain ⟨x,hx⟩ := all
      exact rooted_no π 0 x hx

variable (M I : Type) [Fintype M] [Fintype I] [DecidableEq M] [DecidableEq I]

theorem expand :
    (∑ π : Perm X, mark π A * weight M (σ * π)) = kernel A M σ := by
  let f := fun π : Perm X => mark π A * weight M (σ * π)
  have h : (∑ t : Block A, f (liftBlock A t)) =
      ∑ π : Perm X with keeps π A, f π := by
    refine sum_bij (fun t _ => liftBlock A t) ?_ ?_ ?_ (by intros; rfl)
    · exact fun t _ => mem_filter.mpr ⟨mem_univ _, block_mem A t⟩
    · exact fun _ _ _ _ e => subtypeCongrHom_injective (· ∈ A) e
    · intro π hπ
      obtain ⟨t,ht⟩ := block_exists A _ (mem_filter.mp hπ).2
      exact ⟨t,mem_univ _,ht⟩
  have eq : (∑ π : Perm X with keeps π A, f π) = ∑ π, f π := by
    apply sum_subset (filter_subset _ _)
    intro π hp hn
    have bad : ¬ keeps π A := fun e => hn (mem_filter.mpr ⟨hp,e⟩)
    simp [f,mark,bad]
  change (∑ π, f π) = _
  rw [← eq,← h]
  simp only [f,mark_block,kernel]

def pair (π : Perm X) := ∑ τ : Perm X, weight I τ * weight M (τ * π)

theorem conj_pair (e : Perm X) : pair M I (e * σ * e⁻¹) = pair M I σ := by
  rw [pair,pair, ← Equiv.sum_comp e.permCongr]
  refine sum_congr rfl fun τ _ => ?_
  change weight I (e * τ * e⁻¹) * weight M (e * τ * e⁻¹ * (e * σ * e⁻¹)) = _
  rw [show e * τ * e⁻¹ * (e * σ * e⁻¹) = e * (τ * σ) * e⁻¹ by group,conjugate,conjugate]

theorem trace_pair (q : ℕ) : pair M I (finRotate q) = PagePairings.count M I q := by
  refine sum_congr rfl fun τ _ => ?_
  rw [mul_comm]
  exact congrArg (· * weight I τ) (show weight M (τ * finRotate q) =
    weight M (finRotate q * τ) by simpa [mul_assoc] using
      (conjugate M τ (finRotate q * τ)))

theorem average (k : ℕ) : (∑ π : Perm (Fin (k+1)), rooted π 0 * pair M I π) =
    (k.factorial:ℂ) * PagePairings.count M I (k+1) := by
  cases k with
  | zero =>
    change (∑ π : Perm (Fin 1), rooted π 0 * pair M I π) = _
    rw [Fintype.sum_unique,rooted_yes _ _ (fun x => (Subsingleton.elim _ x).sameCycle _),
      show (default : Perm (Fin 1)) = finRotate 1 from Subsingleton.elim _ _,trace_pair]
    simp
  | succ k =>
    have eq (π : Perm (Fin (k+2))) (h : π.cycleType = {k+2}) :
        pair M I π = PagePairings.count M I (k+2) := by
      obtain ⟨e,rfl⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr
        (cycleType_finRotate.trans h.symm))
      rw [conj_pair,trace_pair]
    simp only [rooted_iff,ite_mul,one_mul,zero_mul,← sum_filter]
    rw [sum_congr rfl (fun π hp => eq π (mem_filter.mp hp).2),
      sum_const,card_of_cycleType_singleton (by omega) (by simp)]
    simp

def coefficient (m n q j : ℕ) :=
  (-1:ℂ)^j * (blockFactor m q j * blockFactor n q j *
    (1 + (j:ℂ) * (q - j : ℕ) / ((m:ℂ) * n)))

theorem subsets [Nonempty M] [Nonempty I] :
    (∑ π : Perm X, term π A * pair M I π) =
      coefficient (Fintype.card M) (Fintype.card I) (Fintype.card X) A.card := by
  unfold pair term coefficient
  rw [← evaluate A M I]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [← expand,mul_sum,mul_sum]
  exact sum_congr rfl fun π _ => by ring

/-- Exact enumeration of all cyclic contractions, including order one.
The factorial on the left is the size of the long-cycle conjugacy class. -/
theorem count [Nonempty M] [Nonempty I] (k : ℕ) :
    (k.factorial:ℂ) * PagePairings.count M I (k+1) =
      ∑ j ∈ range (k+1), (k.choose j:ℂ) *
        coefficient (Fintype.card M) (Fintype.card I) (k+1) j := by
  rw [← average]
  simp only [rooted,sum_mul]
  rw [sum_comm]
  simp_rw [subsets,Fintype.card_fin]
  rw [sum_powerset_apply_card]
  simp [card_erase_of_mem,nsmul_eq_mul]

end
end Theory.RootedCycles
