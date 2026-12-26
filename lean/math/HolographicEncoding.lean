import math.HolographicConverse

/-!
# Explicit two-sided codes and arbitrary edge entanglement

Insert an arbitrary normalized bipartite vector across the boundary.
The two partial traces of this vector supply the same additive entropy
even for a mixed input entangled between X and Y. This realizes the
entropy law and hence both reconstruction maps.
-/
namespace Theory.HolographicCode
noncomputable section
open Matrix Composite Universal Shannon Entanglement
open scoped ComplexOrder Kronecker

variable (X Y : Type*) [DecidableEq X] [DecidableEq Y]
  {A B : Type*} (ψ : A × B → ℂ)

/-- Logical labels stay on their respective sides. Only the appended
state links the two sides. -/
def insert : Matrix ((X × A) × (Y × B)) (X × Y) ℂ :=
  of fun z k => if (z.1.1,z.2.1) = k then ψ (z.1.2,z.2.2) else 0

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

omit [Fintype A] [Fintype B] in
theorem insert_entry (ρ : Matrix (X × Y) (X × Y) ℂ) (i j : (X × A) × (Y × B)) :
    (insert X Y ψ * ρ * (insert X Y ψ)ᴴ) i j =
      ρ (i.1.1,i.2.1) (j.1.1,j.2.1) * ketbra ψ ψ (i.1.2,i.2.2) (j.1.2,j.2.2) := by
  simp [Matrix.mul_apply,insert,ketbra_apply,ite_mul,apply_ite]
  ring

theorem insert_iso (hn : star ψ ⬝ᵥ ψ = 1) : (insert X Y ψ)ᴴ * insert X Y ψ = 1 := by
  ext ⟨x,y⟩ ⟨u,v⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have h : ∑ a, ∑ b, star (ψ (a,b)) * ψ (a,b) = 1 := by
    simpa [dotProduct,Fintype.sum_prod_type] using hn
  by_cases e : x = u <;> by_cases f : y = v <;>
    simp [insert,Fintype.sum_prod_type,Matrix.one_apply,ite_and,
      ite_mul,apply_ite,e,f]
  · exact h
  all_goals grind

omit [Fintype A] in
theorem insert_lost (ρ : Matrix (X × Y) (X × Y) ℂ) :
    lost (insert X Y ψ) ρ = ptraceB ρ ⊗ₖ ptraceB (ketbra ψ ψ) := by
  ext ⟨x,a⟩ ⟨u,c⟩
  simp only [lost,ptraceB_apply,insert_entry,Fintype.sum_prod_type,kronecker_apply,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype B] in
theorem insert_kept (ρ : Matrix (X × Y) (X × Y) ℂ) :
    kept (insert X Y ψ) ρ = ptraceA ρ ⊗ₖ ptraceA (ketbra ψ ψ) := by
  ext ⟨y,b⟩ ⟨v,d⟩
  simp only [kept,ptraceA_apply,insert_entry,Fintype.sum_prod_type,kronecker_apply,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

variable [DecidableEq A] [DecidableEq B]

theorem insert_formula (hn : star ψ ⬝ᵥ ψ = 1) :
    Formula (insert X Y ψ) (fun _ => vonNeumann 1 (ptraceB (ketbra ψ ψ))) := by
  intro ρ hp ht
  constructor
  · rw [insert_lost]
    exact Landauer.product_entropy one_pos (ptraceB_posSemidef hp) ((ptraceB_trace ρ).trans ht)
      (ptraceB_posSemidef (ketbra_posSemidef ψ)) (by rw [ptraceB_trace,ketbra_trace,hn])
  rw [insert_kept,pure_reduced_entropy]
  exact Landauer.product_entropy one_pos (ptraceA_posSemidef hp) ((ptraceA_trace ρ).trans ht)
    (ptraceA_posSemidef (ketbra_posSemidef ψ)) (by rw [ptraceA_trace,ketbra_trace,hn])

theorem insert_code [Nonempty X] [Nonempty Y] (hn : star ψ ⬝ᵥ ψ = 1) :
    Complementary (insert X Y ψ) ∧
    areaTerm (insert X Y ψ) = vonNeumann 1 (ptraceB (ketbra ψ ψ)) := by
  have hi := insert_iso X Y ψ hn
  have law := insert_formula X Y ψ hn
  have ha := ChannelRigidity.constant (N := X × Y) (vonNeumann 1 (ptraceB (ketbra ψ ψ)))
  exact ⟨from_formula hi ha law,(unique_correction hi ha law (flat_pos (X × Y))
    (flat_trace (X × Y))).symm⟩

end
end Theory.HolographicCode
