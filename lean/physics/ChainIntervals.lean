import physics.SiteRegions

/-!
# Intervals of a chain and the supports that cross their ends

At most `2 · 2^(2R)` supports of range `R` cross the ends of an interval, whatever its
length. A support of range `R` cannot cross two nested intervals whose ends are `R` apart.

Adapted from QICLean, Apache License 2.0. See `licenses/NOTICE` for the source files and the changes.
-/

section

section Chain

namespace Theory.Sites

variable {L R : ℕ}

/-- The interval `[a, b)` of the chain of `L` sites: the sites of position at least `a`
and less than `b`. -/
def interval (L a b : ℕ) : Finset (Fin L) := Finset.univ.filter fun i ↦ a ≤ i.val ∧ i.val < b

/-- Membership in an interval. -/
@[simp]
theorem mem_interval {a b : ℕ} {i : Fin L} : i ∈ interval L a b ↔ a ≤ i.val ∧ i.val < b := by
  simp [interval]

/-- Intervals are monotone in their ends. -/
theorem interval_mono {a a' b b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') :
    interval L a b ⊆ interval L a' b' := by
  intro i hi
  rw [mem_interval] at hi ⊢
  omega

/-- An interval `[a, b)` has at most `b - a` sites. -/
theorem card_interval_le (a b : ℕ) : (interval L a b).card ≤ b - a := by
  have h := Finset.card_le_card_of_injOn (fun i : Fin L ↦ i.val)
    (s := interval L a b) (t := Finset.Ico a b)
    (fun i hi ↦ Finset.mem_Ico.mpr (mem_interval.mp hi)) Fin.val_injective.injOn
  rwa [Nat.card_Ico] at h

open scoped symmDiff in
/-- Moving the endpoints of an interval changes it at no more sites than the total displacement
of the two endpoints. -/
theorem card_interval_symmDiff_le_dist (a b c d : ℕ) :
    ((interval L a b) ∆ (interval L c d)).card ≤ Nat.dist a c + Nat.dist b d := by
  have hsub : (interval L a b) ∆ (interval L c d) ⊆
      interval L (min a c) (max a c) ∪ interval L (min b d) (max b d) := by
    intro i hi
    simp only [Finset.mem_symmDiff, mem_interval, Finset.mem_union] at hi ⊢
    omega
  calc
    _ ≤ (interval L (min a c) (max a c) ∪ interval L (min b d) (max b d)).card :=
      Finset.card_le_card hsub
    _ ≤ (interval L (min a c) (max a c)).card +
        (interval L (min b d) (max b d)).card := Finset.card_union_le _ _
    _ ≤ (max a c - min a c) + (max b d - min b d) :=
      Nat.add_le_add (card_interval_le _ _) (card_interval_le _ _)
    _ = Nat.dist a c + Nat.dist b d := by rw [Nat.dist_eq_max_sub_min, Nat.dist_eq_max_sub_min]

open scoped symmDiff in
/-- A clipped coordinate interval enlarged by radius `v` adds at most `2 * v` sites.
The left subtraction is truncated, with no restriction on the endpoint order.
Source: the one-dimensional note, Section 5, `eq:final`. -/
theorem card_interval_enlargement_sdiff_le (L l r v : ℕ) :
    (interval L (l - v) (r + v) \ interval L l r).card ≤ 2 * v := by
  calc
    _ ≤ ((interval L (l - v) (r + v)) ∆ interval L l r).card :=
      Finset.card_le_card Finset.symmDiff_subset_sdiff
    _ ≤ Nat.dist (l - v) l + Nat.dist (r + v) r :=
      card_interval_symmDiff_le_dist _ _ _ _
    _ ≤ 2 * v := by
      rw [Nat.dist_eq_sub_of_le (Nat.sub_le l v),
        Nat.dist_eq_sub_of_le_right (Nat.le_add_right r v)]
      omega

/-- A support of range `R`: a nonempty set of sites of diameter at most `R`. -/
def IsChainSupport (L R : ℕ) (X : Finset (Fin L)) : Prop :=
  X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, y.val ≤ x.val + R

instance (L R : ℕ) : DecidablePred (IsChainSupport L R) := fun X ↦
  inferInstanceAs (Decidable (X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, y.val ≤ x.val + R))

/-- The supports of range `R` of the chain of `L` sites. -/
abbrev ChainSupport (L R : ℕ) := {X : Finset (Fin L) // IsChainSupport L R X}

/-- A support of range `R` has at most `R + 1` sites. -/
theorem IsChainSupport.card_le {X : Finset (Fin L)} (hX : IsChainSupport L R X) :
    X.card ≤ R + 1 := by
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image X (fun x ↦ x.val) hX.1
  have hsub : X.image (fun x : Fin L ↦ x.val) ⊆ Finset.Icc x₀.val (x₀.val + R) := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_Icc.mpr ⟨hmin y hy, hX.2 x₀ hx₀ y hy⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at this
  omega

/-- A support of range `R` split by the interval `[a, b)`, meeting both it and its
complement, lies in the window `[a - R, a + R)` or in the window `[b - R, b + R)`. -/
theorem IsChainSupport.subset_window_of_splits {X : Finset (Fin L)}
    (hX : IsChainSupport L R X) {a b : ℕ}
    (hsplit : (∃ v ∈ X, v ∈ interval L a b) ∧ ∃ v ∈ X, v ∉ interval L a b) :
    X ⊆ interval L (a - R) (a + R) ∨ X ⊆ interval L (b - R) (b + R) := by
  obtain ⟨⟨v, hvX, hv⟩, ⟨w, hwX, hw⟩⟩ := hsplit
  rw [mem_interval] at hv hw
  have hvw := hX.2 v hvX w hwX
  have hwv := hX.2 w hwX v hvX
  by_cases hwa : w.val < a
  · left
    intro x hx
    have h1 := hX.2 x hx v hvX
    have h2 := hX.2 w hwX x hx
    rw [mem_interval]
    omega
  · right
    intro x hx
    have h1 := hX.2 v hvX x hx
    have h2 := hX.2 x hx w hwX
    rw [mem_interval]
    omega

end Theory.Sites

end Chain

end

section

namespace Theory.Sites

variable {L q R : ℕ}

namespace ChainSupport

/-- At most `2^{|W|}` supports lie in a set of sites `W`. -/
theorem card_filter_subset_le (W : Finset (Fin L)) :
    (Finset.univ.filter fun X : ChainSupport L R ↦ X.1 ⊆ W).card ≤ 2 ^ W.card := by
  rw [← Finset.card_powerset]
  exact Finset.card_le_card_of_injOn (fun X ↦ X.1)
    (fun X hX ↦ Finset.mem_powerset.mpr (Finset.mem_filter.mp hX).2)
    (fun X _ Y _ h ↦ Subtype.ext h)

/-- At most `2^n` supports lie in a set of at most `n` sites. -/
theorem card_filter_subset_le_pow_of_card_le {W : Finset (Fin L)} {n : ℕ}
    (hW : W.card ≤ n) :
    (Finset.univ.filter fun X : ChainSupport L R ↦ X.1 ⊆ W).card ≤ 2 ^ n :=
  (card_filter_subset_le W).trans (Nat.pow_le_pow_right (by norm_num) hW)

end ChainSupport

open ChainSupport

/-- The number of supports of range `R` split by an interval: `N_R = 2 · 2^{2R}`, the subsets of
the two windows of `2R` sites around the cut positions. -/
def chainCrossConst (R : ℕ) : ℕ := 2 * 2 ^ (2 * R)

/-- **Split supports of an interval.** At most `N_R` supports of range `R` are split by any
interval of the chain. -/
theorem card_crossingTerms_interval_le (a b : ℕ) :
    (crossingTerms (fun X : ChainSupport L R ↦ X.1) (interval L a b)).card ≤
      chainCrossConst R := by
  classical
  have hcover : crossingTerms (fun X : ChainSupport L R ↦ X.1) (interval L a b) ⊆
      (Finset.univ.filter fun X : ChainSupport L R ↦ X.1 ⊆ interval L (a - R) (a + R)) ∪
        Finset.univ.filter fun X : ChainSupport L R ↦ X.1 ⊆ interval L (b - R) (b + R) := by
    intro X hX
    simp only [crossingTerms, Finset.mem_filter, Finset.mem_univ, true_and] at hX
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact X.2.subset_window_of_splits hX
  have hW : ∀ c : ℕ, (interval L (c - R) (c + R)).card ≤ 2 * R := fun c ↦
    (card_interval_le _ _).trans (by omega)
  calc _ ≤ _ := Finset.card_le_card hcover
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 ^ (2 * R) + 2 ^ (2 * R) :=
        Nat.add_le_add (card_filter_subset_le_pow_of_card_le (hW a))
          (card_filter_subset_le_pow_of_card_le (hW b))
    _ = chainCrossConst R := by rw [chainCrossConst]; ring

/-- **Single splitting of shells.** If a set of diameter at most `R` is split by the interval
`[l - jR, r + jR)`, every later interval of this form contains it, every earlier one is disjoint
from it, and no other one splits it. Radius zero and arbitrary endpoints are allowed. -/
theorem single_splitting_shells {Y : Finset (Fin L)}
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, y.val ≤ x.val + R) {l r j : ℕ}
    (hsplit : (∃ v ∈ Y, v ∈ interval L (l - j * R) (r + j * R)) ∧
      ∃ v ∈ Y, v ∉ interval L (l - j * R) (r + j * R)) :
    (∀ i : ℕ, j < i → Y ⊆ interval L (l - i * R) (r + i * R)) ∧
      (∀ i : ℕ, i < j → Disjoint Y (interval L (l - i * R) (r + i * R))) ∧
      (∀ i : ℕ,
        ((∃ v ∈ Y, v ∈ interval L (l - i * R) (r + i * R)) ∧
          ∃ v ∈ Y, v ∉ interval L (l - i * R) (r + i * R)) → i = j) := by
  have hclose {d e : ℕ} (hde : d + R ≤ e) {x : Fin L}
      (hxY : x ∈ Y) (hx : x ∈ interval L (l - d) (r + d)) :
      Y ⊆ interval L (l - e) (r + e) := by
    intro y hy
    have hdist := And.intro (hY x hxY y hy) (hY y hy x hxY)
    rw [mem_interval] at hx ⊢
    omega
  have hlater : ∀ i : ℕ, j < i → Y ⊆ interval L (l - i * R) (r + i * R) := by
    intro i hji
    obtain ⟨x, hxY, hx⟩ := hsplit.1
    apply hclose ?_ hxY hx
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right R (Nat.succ_le_of_lt hji)
  have hearlier : ∀ i : ℕ, i < j →
      Disjoint Y (interval L (l - i * R) (r + i * R)) := by
    intro i hij
    refine Finset.disjoint_left.mpr (fun x hxY hx ↦ ?_)
    obtain ⟨y, hyY, hy⟩ := hsplit.2
    apply hy (hclose ?_ hxY hx hyY)
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right R (Nat.succ_le_of_lt hij)
  refine ⟨hlater, hearlier, ?_⟩
  intro i hi
  rcases lt_trichotomy i j with hij | hij | hji
  · obtain ⟨x, hxY, hx⟩ := hi.1
    exact False.elim (Finset.disjoint_left.mp (hearlier i hij) hxY hx)
  · exact hij
  · obtain ⟨x, hxY, hx⟩ := hi.2
    exact False.elim (hx (hlater i hji hxY))

/-- **Shells `R` apart are split by disjoint sets of supports.** No support of range `R` is split
by both the shell `[l - (j + 1) R, r + (j + 1) R)` and the shell
`[l - (j' + 1) R, r + (j' + 1) R)` with `j < j'`. -/
theorem not_splits_two_shells {X : Finset (Fin L)} (hX : IsChainSupport L R X) {l r j j' : ℕ}
    (hjj : j < j')
    (h₁ : (∃ v ∈ X, v ∈ interval L (l - (j + 1) * R) (r + (j + 1) * R)) ∧
      ∃ v ∈ X, v ∉ interval L (l - (j + 1) * R) (r + (j + 1) * R))
    (h₂ : (∃ v ∈ X, v ∈ interval L (l - (j' + 1) * R) (r + (j' + 1) * R)) ∧
      ∃ v ∈ X, v ∉ interval L (l - (j' + 1) * R) (r + (j' + 1) * R)) : False := by
  have heq := (single_splitting_shells hX.2 h₁).2.2 (j' + 1) h₂
  omega

end Theory.Sites

end
