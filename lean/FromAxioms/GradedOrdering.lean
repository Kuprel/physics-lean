import FromAxioms.MatchingEnumeration

/-!
# Chronological ordering and the fermionic permutation sign

Insert in decreasing time order, preserving the input order of ties.
Each inverted pair of odd slots costs a minus sign. In the resulting
word a contraction moves its left endpoint across the skipped slots
before the two endpoints are removed.
-/
namespace FromAxioms.Diagrams
noncomputable section

variable {F : Type*}

def chronological (t : F → ℝ) (x : List F) := x.insertionSort (fun f g => t g ≤ t f)

theorem ordered (t : F → ℝ) (x : List F) :
    (chronological t x).Perm x ∧ (chronological t x).Pairwise (fun f g => t g ≤ t f) := by
  let : Std.Total (fun f g => t g ≤ t f) := ⟨fun f g => le_total _ _⟩
  let : IsTrans F (fun f g => t g ≤ t f) := ⟨fun _ _ _ h k => le_trans k h⟩
  exact ⟨List.perm_insertionSort _ x,List.pairwise_insertionSort _ x⟩

def inversions (odd : F → Bool) (t : F → ℝ) : List F → ℕ
  | [] => 0
  | f :: l => l.countP (fun g => odd f && odd g && decide (t f < t g)) + inversions odd t l

def crossings (odd : F → Bool) (d : Diagram F) :=
  (d.map (fun e => e.skipped.countP (fun g => odd e.first && odd g))).sum

def lines (c : F → F → ℂ) (d : Diagram F) := (d.map (fun e => c e.first e.last)).prod

theorem jump_sign (odd : F → Bool) (f : F) (l : List F) :
    jump odd f l = (-1:ℂ)^(l.countP (fun g => odd f && odd g)) := by
  induction l with
  | nil => simp [jump]
  | cons g l ih =>
    rw [List.countP_cons,pow_add,← ih]
    change swap odd f g * jump odd f l = _
    cases h : odd f <;> cases k : odd g <;> simp [swap,h,k]

theorem line_sign (odd : F → Bool) (c : F → F → ℂ) (d : Diagram F) :
    weight odd c d = (-1:ℂ)^crossings odd d * lines c d := by
  induction d with
  | nil => simp [weight,crossings,lines]
  | cons e l ih =>
    change jump odd e.first e.skipped * c e.first e.last * weight odd c l = _
    rw [jump_sign,ih]
    simp only [crossings,List.map_cons,List.sum_cons,pow_add,lines,List.prod_cons]
    ring

variable {A : Type*} [Ring A] [Algebra ℂ A] (D : Free F A)

def orderedValue (t : F → ℝ) (x : List F) :=
  (-1:ℂ)^inversions D.odd t x * D.expect (chronological t x)

def amplitude (t : F → ℝ) (x : List F) (d : Diagram F) :=
  (-1:ℂ)^(inversions D.odd t x + crossings D.odd d) * lines D.c d

open scoped Classical in
def pairings (t : F → ℝ) (x : List F) := (diagrams (chronological t x)).toFinset

theorem mem_pairings (t : F → ℝ) (x : List F) (d : Diagram F) :
    d ∈ pairings t x ↔ Matches (chronological t x) d := by
  classical
  rw [pairings,List.mem_toFinset]
  exact (exact_matchings _).2 d

theorem time_ordered_wick (t : F → ℝ) (x : List F) :
    orderedValue D t x = ∑ d ∈ pairings t x, amplitude D t x d := by
  classical
  rw [orderedValue,wick,total,pairings,← List.sum_toFinset _ (exact_matchings _).1,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [line_sign,amplitude,pow_add,mul_assoc]


end
end FromAxioms.Diagrams
