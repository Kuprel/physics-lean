import math.ReversibleModels
import math.CompleteReadouts
import physics.Axioms

/-!
# Consequences of the choice of state and effect sets

A submonoid already supplies sequential composition. Its inverse
condition behaves differently. The finite-order argument gives a
sufficient condition, and an explicit counterexample explains the
importance of which vectors the preparations span.
-/
namespace Theory.Axioms
open Set ModelOperations OperationModels

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : Operations V}

theorem A1.of_tests (u : Module.Dual ℝ V)
    (h : O.states = {x | u x = 1 ∧ ∀ e ∈ O.effects, e x ∈ Icc (0:ℝ) 1}) : A1 O := by
  unfold A1
  rw [h]
  exact state_convex _ _

theorem A2.of_full (full : Full O) : A2 O :=
  fun _ hf _ he => postcompose O full hf he

theorem A3.of_full {ι : Type*} [Fintype ι] (full : Full O) {C : V →ₗ[ℝ] Matrix ι ι ℂ}
    (pos : ∀ x ∈ O.states, ∀ i, 0 ≤ (C x i i).re)
    (sum : ∀ x ∈ O.states, ∑ i, (C x i i).re = 1) : A3 O C := by
  intro p hp
  have valid : ∀ i, p i ∈ Icc (0:ℝ) 1 := by
    intro i
    rcases hp i with h|h <;> simp [h]
  exact ⟨combine C p,full _ (combine_valid O C pos sum valid),fun _ _ => rfl⟩

theorem A3.complete_of_full (full : Full O) {n : ℕ} (Q : CompleteReadouts.Complete O n) :
    A3 O Q.readings := by
  apply A3.of_full full
  · intro x hx i
    rw [Q.diagonal_re]
    exact (O.valid _ (Q.test i) hx).1
  · intro x hx
    simpa using Q.total x hx

theorem nonconvex_states : ¬ A1 (silent ({0,1} : Set ℝ)) := by
  intro h
  have e := h (x := 0) (y := 1) (by simp [silent,rigid]) (by simp [silent,rigid])
    (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [silent,rigid] at e

theorem test_not_preserved : ¬ A2 degenerate := by
  intro h
  have e := h 0 (by simp [degenerate]) LinearMap.id (by simp [degenerate])
  change LinearMap.id.comp (0 : Module.End ℝ ℝ) = (LinearMap.id : Module.End ℝ ℝ) at e
  exact zero_ne_one (show (0:ℝ) = 1 from DFunLike.congr_fun e 1)

/-- Sequential testing can be vacuous. Grouping and approximation
still require the existence of appropriate tests. -/
theorem no_binary_tests :
    let O := silent ({1} : Set ℝ)
    A2 O ∧ ¬ BinaryTests O LinearMap.id ∧
    ¬ A3 O (0 : ℝ →ₗ[ℝ] Matrix Unit Unit ℂ) ∧ ¬ BitCompleteness O := by
  intro O
  refine ⟨fun _ _ _ h => (notMem_empty _ h).elim,
    fun h => notMem_empty _ h.1, ?_, ?_⟩
  · intro h
    obtain ⟨_,he,_⟩ := h 0 (fun _ => Or.inl rfl)
    exact notMem_empty _ he
  · intro h
    obtain ⟨_,he,_⟩ := h.1 0 (by intro x _; simp) 1 one_pos
    exact notMem_empty _ he

end Theory.Axioms
