import FromAxioms.TreeDiagrams

/-!
# Symmetry factors of tree diagrams

Choose the relabelings allowed by the interaction, with external slots
fixed. For a local monomial of degree r at n indistinguishable vertices
the full labeling count is n! (r!)ⁿ. The result applies to any finite
group of relabelings preserving signed amplitudes.
-/
namespace FromAxioms.Diagrams
noncomputable section

variable {F : Type*}
open MulAction
open scoped Classical

abbrev Labels (n r : ℕ) := Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin r))

theorem label_count (n r : ℕ) : Fintype.card (Labels n r) = n.factorial * r.factorial^n := by
  simp [Labels,Fintype.card_perm]

section
variable (G : Type*) [Group G] [Fintype G] {X : Type*} [Fintype X] [MulAction G X]
variable (w : X → ℂ)

def reduced :=
  ∑ o : orbitRel.Quotient G X, w o.out / (Nat.card (stabilizer G o.out) : ℂ)

theorem orbit_sum (h : ∀ (g : G) x, w (g • x) = w x) :
    (∑ x, w x) / Fintype.card G = reduced G w := by
  let e := selfEquivSigmaOrbits G X
  rw [← e.symm.sum_comp w,Fintype.sum_sigma,Finset.sum_div,reduced]
  refine Finset.sum_congr rfl fun o _ => ?_
  have he : ∀ y : orbit G o.out, w (e.symm ⟨o,y⟩) = w o.out := by
    intro y
    change w y.val = _
    obtain ⟨g,hg⟩ := y.property
    rw [← hg,h]
  simp_rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  rw [← card_orbit_mul_card_stabilizer_eq_card_group G o.out,Nat.cast_mul]
  have hn : Nonempty (orbit G o.out) := ⟨⟨o.out,mem_orbit_self _⟩⟩
  have hp : (Fintype.card (orbit G o.out) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
end

variable {V : Type*} [Finite V] (p : F → V) {A : Type*} [Ring A] [Algebra ℂ A]
  (D : Free F A) (t : F → ℝ) (x : List F)

theorem symmetry_factors (h : x.length + 2 = 2 * Nat.card V)
    (G : Type*) [Group G] [Fintype G] [MulAction G ↥(trees p t x)]
    (hs : ∀ (g : G) (d : ↥(trees p t x)), amplitude D t x (g • d : ↥(trees p t x)).val = amplitude D t x d) :
    (orderedValue D t x - disconnected p D t x) / Fintype.card G =
      reduced G (fun d : ↥(trees p t x) => amplitude D t x d) := by
  rw [tree_expansion p D t x h,← Finset.sum_coe_sort]
  exact orbit_sum G _ hs


end
end FromAxioms.Diagrams
