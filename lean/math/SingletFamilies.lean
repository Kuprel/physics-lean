import math.SingletTransfer
import math.PacketFamily
import math.UnsolvedTargets

/-!
# A dictionary at arbitrary particle number

Prepare any finite list of bilocal singlets, including the empty list.
Time shifts act on all their arguments simultaneously. The two spaces
are the closures of the preparations inside the coloured Fock space
and the uncoloured cluster Fock space respectively. The latter has
one collective slot per occupied colour and no colour labels.
-/
namespace Theory.SingletFamilies
noncomputable section
set_option autoImplicit false
open BosonPermanent SingletClusters PacketFamily HamiltonianDictionary
open SingletPackets (Coloured)
open scoped InnerProductSpace

abbrev Prep (I : Type) := Σ k : ℕ, Legs (Fin k) → I

variable {I : Type}

def vac : Prep I := ⟨0,fun i => i.1.elim0⟩

def time (α : Act I) : Act (Prep I) where
  change t p := ⟨p.1,α.change t ∘ p.2⟩
  zero := by rintro ⟨n,p⟩; simp only [Function.comp_def,α.zero]
  add := by rintro t s ⟨n,p⟩; simp only [Function.comp_def,α.add]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {x : I → H} {α : Act I}

def boundary (D : ℕ) (x : I → H) (p : Prep I) : Fock (Coloured D H) :=
  weight (2*D) ^ p.1 • raw D (x ∘ p.2)

def collective (D : ℕ) (x : I → H) (p : Prep I) : Fock (Fock H) :=
  weight (2*D) ^ p.1 • assemble D (x ∘ p.2)

theorem matching (D : ℕ) (x : I → H) (p q : Prep I) :
    ⟪collective D x p,collective D x q⟫_ℂ = ⟪boundary D x p,boundary D x q⟫_ℂ := by
  simp only [collective,boundary,inner_smul_left,inner_smul_right,assemble_inner]

theorem boundary_inner (D : ℕ) (x : I → H) (p q : Prep I) :
    ⟪boundary D x p,boundary D x q⟫_ℂ =
      (starRingEnd ℂ) (weight (2*D) ^ p.1) * (weight (2*D) ^ q.1 *
        ∑ a, ∑ b, term (propagator (x ∘ p.2) (x ∘ q.2)) D a b) := by
  rw [boundary,boundary,inner_smul_left,inner_smul_right,raw,raw,sum_inner]
  simp only [inner_sum,component_inner]

theorem vacuum (D : ℕ) (x : I → H) :
    ⟪boundary D x vac,boundary D x vac⟫_ℂ = 1 := by
  have e (g : Legs (Fin 0) → Legs (Fin 0) → ℂ) :
      (∑ a, ∑ b, term g D a b) = 1 := by
    rw [Fintype.sum_unique,Fintype.sum_unique,term,contractions,Fintype.sum_unique,
      Fintype.prod_empty]
  unfold vac
  rw [boundary_inner,e]
  simp

theorem stationary_boundary (D : ℕ) (s : Stationary α x) :
    Stationary (time α) (boundary D x) := by
  constructor
  · intro t i j
    simp only [boundary_inner,time,term,contractions,propagator,Function.comp_apply,s.invariant]
  intro i j
  have t (a : Fin i.1 → Fin D) (b : Fin j.1 → Fin D) :
      Continuous (fun u => term (propagator (x ∘ i.2) (x ∘ α.change u ∘ j.2)) D a b) := by
    unfold term contractions
    refine continuous_finsetSum _ fun e _ => ?_
    refine continuous_finsetProd _ fun k _ => ?_
    by_cases h : tag a k = tag b (e k)
    · simp only [h,ite_true]
      exact s.regular _ _
    simp only [h,ite_false]
    exact continuous_const
  simp only [boundary_inner]
  have r : Continuous (fun u => ∑ a, ∑ b,
      term (propagator (x ∘ i.2) (x ∘ α.change u ∘ j.2)) D a b) :=
    continuous_finsetSum Finset.univ fun a _ => continuous_finsetSum Finset.univ fun b _ => t a b
  have u : Continuous (fun _ : ℝ => weight (2*D) ^ j.1) := continuous_const
  have v : Continuous (fun _ : ℝ => (starRingEnd ℂ) (weight (2*D) ^ i.1)) := continuous_const
  exact v.mul (u.mul r)

theorem stationary_collective (D : ℕ) (s : Stationary α x) :
    Stationary (time α) (collective D x) := by
  have h := stationary_boundary D s
  constructor
  · intro t i j
    rw [matching,matching,h.invariant]
  intro i j
  simp_rw [matching]
  exact h.regular i j

theorem normalized_vacuum (D : ℕ) (s : Stationary α x) :
    amplitude (stationary_collective D s) vac (silent (Prep I)) = 1 ∧
    amplitude (stationary_boundary D s) vac (silent (Prep I)) = 1 := by
  constructor <;> apply normalized
  · rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),matching,vacuum]
    simp
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),vacuum]
  simp

theorem unitary (D : ℕ) (s : Stationary α x) :
    ∃ T : space (collective D x) ≃ₗᵢ[ℂ] space (boundary D x),
      (∀ p, T (state (collective D x) p) = state (boundary D x) p) ∧
      Conjugates (Stone.generator (flow (stationary_collective D s)))
        (Stone.generator (flow (stationary_boundary D s))) T ∧
      ∀ p, ∀ J : Pulse (Prep I), amplitude (stationary_collective D s) p J =
        amplitude (stationary_boundary D s) p J := by
  obtain ⟨T,ht⟩ := PacketFamily.unitary (matching D x)
  exact ⟨T,ht,generators _ _ ht,sources _ _ ht⟩

theorem dictionary (D : ℕ) (s : Stationary α x) :
    UnsolvedTargets.duality (state (collective D x) vac) (state (boundary D x) vac)
      (action (flow (stationary_collective D s))) (action (flow (stationary_boundary D s)))
      (fun i => transition (collective D x) i) (fun i => transition (boundary D x) i)
      (amplitude (stationary_collective D s) vac) (amplitude (stationary_boundary D s) vac) :=
  PacketFamily.duality _ _ (matching D x) vac

end
end Theory.SingletFamilies
