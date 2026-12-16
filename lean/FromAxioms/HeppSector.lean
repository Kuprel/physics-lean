import FromAxioms.HeppTrees
import FromAxioms.FaceTaylor

/-!
# Symanzik polynomials in a projective sector

Index the internal lines in increasing order of Schwinger parameter.
Normalize the largest to 1 and use the other coordinates for successive
ratios. Reserve the last coordinate for the overall Taylor integral.
For a tree T the product of the lines outside T has exponent equal to
the number of omitted edges in the corresponding initial segment.
-/
namespace FromAxioms.HeppSector
open HeppTrees FaceTaylor Finset
noncomputable section

abbrev Edge (n : ℕ) := Fin (n+1)
abbrev Order (n : ℕ) := Equiv.Perm (Edge n)
variable {n : ℕ}

def cut (i : Edge n) : ℕ := if i.val < n then i.val+1 else 0
def weight (w : Order n) (e : Edge n) : ℕ := (w e).val
def block (w : Order n) (i : Edge n) := univ.filter fun e => weight w e < cut i

theorem nested (w : Order n) (i j : Edge n) :
    block w i ⊆ block w j ∨ block w j ⊆ block w i := by
  rcases le_total (cut i) (cut j) with h | h
  · left; intro e he
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp he).2 h⟩
  · right; intro e he
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp he).2 h⟩

theorem greedy (G : Trees (Edge n)) (w : Order n) :
    ∃ T ∈ G.bases, G.Best (weight w) T :=
  G.greedy _ (fun _ _ h => w.injective (Fin.ext h))

def line (w : Order n) (e : Edge n) (x : Point (Edge n)) :=
  ∏ i, x i ^ (if weight w e < cut i then 1 else 0 : ℕ)

theorem line_regular (w : Order n) (e : Edge n) : Regular (line w e) := by
  unfold line
  exact Regular.prod _ (F := fun i x => x i ^ (if weight w e < cut i then 1 else 0 : ℕ))
    (fun i _ => (Regular.coord i).pow _)

theorem line_nonneg (w : Order n) (e : Edge n) {x : Point (Edge n)} (hx : x ∈ cube _) :
    0 ≤ line w e x := prod_nonneg fun i _ => pow_nonneg (hx.1 i) _

theorem largest (w : Order n) (x : Point (Edge n)) :
    line w (w.symm (Fin.last n)) x = 1 := by
  unfold line
  apply prod_eq_one
  intro i _
  have h : ¬weight w (w.symm (Fin.last n)) < cut i := by
    simp only [weight,Equiv.apply_symm_apply,Fin.val_last,cut]
    split <;> omega
  simp [h]

def degree (w : Order n) (T : Finset (Edge n)) (i : Edge n) :=
  hits (weight w) (cut i) (univ \ T)

theorem minimum {G : Trees (Edge n)} {w : Order n} {T U : Finset (Edge n)}
    (h : G.Best (weight w) T) (hu : U ∈ G.bases) (i : Edge n) :
    degree w T i ≤ degree w U i := by
  have e (S : Finset (Edge n)) : degree w S i + hits (weight w) (cut i) S =
      hits (weight w) (cut i) univ := sum_sdiff (subset_univ S)
  have := h U hu (cut i)
  have := e U
  have := e T
  omega

theorem monotone (w : Order n) {U F : Finset (Edge n)} (hf : F ⊆ U) (i : Edge n) :
    degree w U i ≤ degree w F i :=
  sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (Subset.refl _) hf) (by intros; omega)

def monomial (w : Order n) (S : Finset (Edge n)) (x : Point (Edge n)) :=
  ∏ e ∈ univ \ S, line w e x

def leading (w : Order n) (T : Finset (Edge n)) (x : Point (Edge n)) :=
  ∏ i, x i ^ degree w T i

def reduced (w : Order n) (T S : Finset (Edge n)) (x : Point (Edge n)) :=
  ∏ i, x i ^ (degree w S i - degree w T i)

theorem extract {w : Order n} {T S : Finset (Edge n)}
    (h : ∀ i, degree w T i ≤ degree w S i) (x : Point (Edge n)) :
    monomial w S x = leading w T x * reduced w T S x := by
  unfold monomial line leading reduced
  rw [prod_comm,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_add,Nat.add_sub_of_le (h i)]
  exact prod_pow_eq_pow_sum _ _ _

theorem regular (w : Order n) (T S : Finset (Edge n)) : Regular (reduced w T S) :=
  Regular.prod _ (F := fun i x => x i ^ (degree w S i - degree w T i))
    (fun i _ => (Regular.coord i).pow _)

theorem nonneg (w : Order n) (T S : Finset (Edge n)) {x : Point (Edge n)} (hx : x ∈ cube _) :
    0 ≤ reduced w T S x := prod_nonneg fun i _ => pow_nonneg (hx.1 i) _

end
end FromAxioms.HeppSector
