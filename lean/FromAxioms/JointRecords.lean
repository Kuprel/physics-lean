import FromAxioms.RecordCrossing

/-!
# Simultaneous routing of independent records to a common output

Integral max-flow/min-cut with a supply at every vertex and a single sink.
Cycles, loops and capacities in both directions are allowed. The proof
inserts one unit at a time. On a maximal set of reachable vertices, the
last edge to a new vertex is untouched, even if it must be used in reverse.
-/
namespace FromAxioms.JointRecords
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def Feasible (o : V) (cap f : V → V → ℕ) : Prop :=
  (∀ i j, f i j ≤ cap i j) ∧ ∀ j, f o j = 0

def Supply (o : V) (b : V → ℕ) (f : V → V → ℕ) : Prop :=
  ∀ i, i ≠ o → (∑ j, f i j) = b i + ∑ j, f j i

theorem cut_balance {o : V} {b : V → ℕ} {f : V → V → ℕ}
    (h : Supply o b f) (s : Finset V) (ho : o ∉ s) :
    (∑ i ∈ s, ∑ j ∈ sᶜ, f i j) =
      (∑ i ∈ s, b i) + ∑ i ∈ s, ∑ j ∈ sᶜ, f j i := by
  have hh := sum_congr (s₁ := s) rfl fun i hi => h i (by rintro rfl; contradiction)
  simp_rw [← sum_add_sum_compl s, sum_add_distrib] at hh
  rw [show (∑ i ∈ s, ∑ j ∈ s, f j i) = ∑ i ∈ s, ∑ j ∈ s, f i j from sum_comm] at hh
  omega

private def bit (x i : V) : ℕ := if i = x then 1 else 0

private def Routes (o : V) (b : V → ℕ) (cap f : V → V → ℕ) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∃ g, Feasible o cap g ∧
    (∀ i, i ≠ o → (∑ j, g i j) + bit x i = b i + ∑ j, g j i) ∧
    ∀ i j, i ∉ s ∨ j ∉ s → g i j = f i j

private theorem extend {o x y : V} {b : V → ℕ} {cap f : V → V → ℕ} {s : Finset V}
    (hs : Routes o b cap f s) (ho : o ∉ s) (hx : x ∈ s) (hy : y ∉ s)
    (edge : f x y < cap x y ∨ 0 < f y x) :
    Routes o b cap f (insert y s) := by
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  case inr =>
    obtain ⟨g,hg,hb,he⟩ := hs z hz
    exact ⟨g,hg,hb,fun i j hij => he i j (hij.imp
      (fun h hi => h (mem_insert_of_mem hi)) (fun h hj => h (mem_insert_of_mem hj)))⟩
  obtain ⟨g,hg,hb,he⟩ := hs x hx
  have hox : o ≠ x := by rintro rfl; contradiction
  rcases edge with hf|hr
  · let a := fun i j => g i j + bit x i * bit z j
    refine ⟨a, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j
      by_cases hi : i = x
      · subst i
        by_cases hj : j = z
        · subst j
          simpa [a, bit, he x z (Or.inr hy)] using hf
        · simpa [a,bit,hj] using hg.1 x j
      · simpa [a,bit,hi] using hg.1 i j
    · intro j
      simp [a,bit,hox,hg.2]
    · intro i hi
      simp only [a, sum_add_distrib, ← mul_sum, ← sum_mul]
      have one (t : V) : (∑ j, bit t j) = 1 := by simp [bit]
      rw [one, one, mul_one, one_mul, hb i hi]
      omega
    · intro i j hij
      simp only [mem_insert, not_or] at hij
      rcases hij with h|h
      · have hn : i ≠ x := by rintro rfl; exact h.2 hx
        simp [a,bit,hn,he i j (Or.inl h.2)]
      · simp [a,bit,h.1,he i j (Or.inr h.2)]
  · let a := fun i j => g i j - bit z i * bit x j
    have ha (i j : V) : a i j + bit z i * bit x j = g i j := by
      apply Nat.sub_add_cancel
      by_cases hi : i = z
      · subst i
        by_cases hj : j = x
        · subst j
          simpa [bit, he z x (Or.inl hy)] using Nat.succ_le_of_lt hr
        · simp [bit,hj]
      · simp [bit,hi]
    refine ⟨a, ⟨fun i j => le_trans (Nat.sub_le ..) (hg.1 i j),
      fun j => by simp [a,hg.2]⟩, ?_, ?_⟩
    · intro i hi
      have h := hb i hi
      simp_rw [← ha, sum_add_distrib, ← mul_sum, ← sum_mul] at h
      have one (t : V) : (∑ j, bit t j) = 1 := by simp [bit]
      rw [one, one, mul_one, one_mul] at h
      omega
    · intro i j hij
      simp only [mem_insert, not_or] at hij
      rcases hij with h|h
      · simp [a,bit,h.1,he i j (Or.inl h.2)]
      · have hn : j ≠ x := by rintro rfl; exact h.2 hx
        simp [a,bit,hn,he i j (Or.inr h.2)]


/-- Integral simultaneous routing. No acyclicity assumption is needed. -/
theorem jointRecords (o : V) (bits : V → ℕ) (cap : V → V → ℕ) :
    (∃ f : V → V → ℕ, (∀ i j, f i j ≤ cap i j) ∧ (∀ j, f o j = 0) ∧
      ∀ i, i ≠ o → (∑ j, f i j) = bits i + ∑ j, f j i) ↔
    ∀ s : Finset V, o ∉ s → (∑ i ∈ s, bits i) ≤ ∑ i ∈ s, ∑ j ∈ sᶜ, cap i j := by
  constructor
  · rintro ⟨f,hf,_,hb⟩ s ho
    apply le_trans _ (sum_le_sum (s := s) fun i _ =>
      sum_le_sum (s := sᶜ) fun j _ => hf i j)
    rw [cut_balance (b := bits) (o := o) hb s ho]
    exact Nat.le_add_right ..
  · intro hcut
    classical
    induction h : ∑ i, bits i using Nat.strong_induction_on generalizing bits with
    | h n ih =>
      by_cases hp : ∃ p, p ≠ o ∧ 0 < bits p
      swap
      · push Not at hp
        exact ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, fun _ => rfl, fun i hi => by
          simp [Nat.eq_zero_of_le_zero (hp i hi)]⟩
      obtain ⟨p,_,hp⟩ := hp
      let b := fun i => bits i - bit p i
      have hb (i) : b i + bit p i = bits i := by
        apply Nat.sub_add_cancel
        by_cases hi : i = p
        · simpa [bit, hi] using Nat.succ_le_of_lt hp
        · simp [bit, hi]
      have hsum : (∑ i, b i) < n := by
        rw [← h]
        conv_rhs => arg 2; ext i; rw [← hb i]
        rw [sum_add_distrib, show (∑ i, bit p i) = 1 by simp [bit]]
        omega
      obtain ⟨f,hf,ho,hb'⟩ := ih _ hsum b (fun s hs =>
        le_trans (sum_le_sum fun _ _ => Nat.sub_le ..) (hcut s hs)) rfl
      let sets := univ.filter fun s : Finset V => p ∈ s ∧ Routes o bits cap f s
      have singleton : ({p} : Finset V) ∈ sets := by
        refine mem_filter.mpr ⟨mem_univ _,mem_singleton_self p,?_⟩
        intro x hx
        rw [mem_singleton.mp hx]
        refine ⟨f,⟨hf,ho⟩,?_,fun _ _ _ => rfl⟩
        intro i hi
        rw [hb' i hi, add_right_comm, hb i]
      obtain ⟨s,hs,hmax⟩ := exists_max_image sets card ⟨_,singleton⟩
      obtain ⟨hps,hr⟩ := (mem_filter.mp hs).2
      by_cases hos : o ∈ s
      · obtain ⟨g,⟨hg,hgo⟩,hgb,_⟩ := hr o hos
        exact ⟨g,hg,hgo,fun i hi => by simpa [bit,hi] using hgb i hi⟩
      have blocked (i) (hi : i ∈ s) (j) (hj : j ∈ sᶜ) :
          f i j = cap i j ∧ f j i = 0 := by
        have hn := mem_compl.mp hj
        have bad : ¬ (f i j < cap i j ∨ 0 < f j i) := by
          intro he
          exact (card_lt_card (ssubset_insert hn)).not_ge (hmax (insert j s)
            (mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem hps, extend hr hos hi hn he⟩))
        have := hf i j
        omega
      have out := sum_congr (s₁ := s) rfl fun i hi => sum_congr (s₁ := sᶜ) rfl
        fun j hj => (blocked i hi j hj).1
      have incoming : (∑ i ∈ s, ∑ j ∈ sᶜ, f j i) = 0 :=
        sum_eq_zero fun i hi => sum_eq_zero fun j hj => (blocked i hi j hj).2
      have hbound := hcut s hos
      rw [← out, cut_balance (b := b) (o := o) hb' s hos, incoming] at hbound
      have need := sum_congr (s₁ := s) rfl fun i _ => hb i
      rw [sum_add_distrib, show (∑ i ∈ s, bit p i) = 1 by simp [bit,hps]] at need
      rw [← need, add_zero] at hbound
      exact False.elim (Nat.not_succ_le_self _ hbound)

end FromAxioms.JointRecords

