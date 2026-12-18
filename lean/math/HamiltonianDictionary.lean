import math.StoneConverse
import math.VacuumDictionary

/-!
# Transport of time translations and their full generators

For strongly continuous unitary groups on potentially different Hilbert
spaces, a fixed unitary intertwines all time translations exactly when it
transports the Hamiltonian graph in both directions. The derivative
domains need not be the full spaces.
-/

namespace Theory.HamiltonianDictionary
noncomputable section
open Stone CyclicDictionary

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def action (F : Stone.Flow H) (t : ℝ) (x : H) := F.U t x

theorem paired (F : Stone.Flow H) : Paired (action F) Neg.neg := by
  intro t x y
  have e : F.U t (F.U (-t) y) = y := by rw [← F.add,add_neg_cancel,F.zero]
  exact (congrArg (inner ℂ (F.U t x)) e).symm.trans ((F.U t).inner_map_map _ _)

/-- Transport of the entire graph of a possibly unbounded operator. -/
def Conjugates (A : H →ₗ.[ℂ] H) (B : K →ₗ.[ℂ] K) (T : H ≃ₗᵢ[ℂ] K) : Prop :=
  ∀ x y, (x,y) ∈ A.graph ↔ (T x,T y) ∈ B.graph

variable {A : H →ₗ.[ℂ] H} {B : K →ₗ.[ℂ] K} {T : H ≃ₗᵢ[ℂ] K}

theorem Conjugates.domain (e : Conjugates A B T) (x : H) : x ∈ A.domain ↔ T x ∈ B.domain := by
  constructor
  · intro hx
    exact LinearPMap.mem_domain_of_mem_graph ((e _ _).mp (A.mem_graph ⟨x,hx⟩))
  intro hx
  have m : (T x,T (T.symm (B ⟨T x,hx⟩))) ∈ B.graph := by
    rw [T.apply_symm_apply]
    exact B.mem_graph ⟨T x,hx⟩
  exact LinearPMap.mem_domain_of_mem_graph ((e _ _).mpr m)

variable {F : Stone.Flow H} {G : Stone.Flow K}

theorem send (e : ∀ t x, T (F.U t x) = G.U t (T x)) {x y : H}
    (a : (x,y) ∈ (generator F).graph) : (T x,T y) ∈ (generator G).graph := by
  obtain ⟨z,hx,hy⟩ := (generator F).mem_graph_iff.mp a
  change z.val = x at hx
  change generator F z = y at hy
  subst x y
  have t : HasDerivAt (fun t => G.U t (T z.val)) (-Complex.I • T (generator F z)) 0 := by
    have h := ((T.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
      (x := F.U 0 z.val)).comp_hasDerivAt 0 (Stone.at_zero F z)
    change HasDerivAt (fun t => T (F.U t z.val)) (T (-Complex.I • generator F z)) 0 at h
    simpa only [e,map_smul] using h
  let u : (generator G).domain := ⟨T z.val,t.differentiableAt⟩
  exact (generator G).mem_graph_iff.mpr ⟨u,rfl,
    smul_right_injective K (neg_ne_zero.mpr Complex.I_ne_zero) ((Stone.at_zero G u).unique t)⟩

theorem transport (e : ∀ t x, T (F.U t x) = G.U t (T x)) :
    Conjugates (generator F) (generator G) T := by
  have rev (t : ℝ) (y : K) : T.symm (G.U t y) = F.U t (T.symm y) :=
    T.symm_apply_eq.mpr (by rw [e,T.apply_symm_apply])
  intro x y
  exact ⟨send e,fun h => by simpa using send rev h⟩

def pull (G : Stone.Flow K) (T : H ≃ₗᵢ[ℂ] K) : Stone.Flow H where
  U t := (T.trans (G.U t)).trans T.symm
  zero x := by change T.symm (G.U 0 (T x)) = x; rw [G.zero,T.symm_apply_apply]
  add t s x := by simp [G.add]
  strong x := T.symm.continuous.comp (G.strong (T x))

variable [CompleteSpace H]

theorem iff_generator :
    (∀ t x, T (F.U t x) = G.U t (T x)) ↔ Conjugates (generator F) (generator G) T := by
  refine ⟨transport,fun h => ?_⟩
  have p (t : ℝ) (x : H) : T ((pull G T).U t x) = G.U t (T x) := T.apply_symm_apply _
  suffices F = pull G T by rw [this]; exact p
  apply StoneConverse.flow_unique
  apply LinearPMap.eq_of_eq_graph
  ext ⟨x,y⟩
  exact (h x y).trans ((transport p) x y).symm

end
end Theory.HamiltonianDictionary
