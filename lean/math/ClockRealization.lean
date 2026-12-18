import math.FiniteRankClock
import math.EffectProbability
import math.SchrodingerEvolution

/-!
# What the clock readings determine in a fixed quantum chart

Only the action on normalized states is visible. The ambient vector
space can have arbitrary unused coordinates, even infinitely many.
The finite-dimensional translate space needed for continuity comes
from the chart itself.
-/
namespace Theory.Clock
open Matrix ModelOperations StateEffects StateAutomorphisms KadisonWigner
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : Operations V}
  {N : ℕ} {D : ℝ → O.changesˣ}
open scoped ComplexOrder
variable {C : V →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ}

/-- Access to all matrix effects separates preparations in the chart. -/
theorem chart_separates (hc : Identifies O C)
    (x : V) (hx : x ∈ O.states) (y : V) (hy : y ∈ O.states)
    (eq : ∀ e ∈ O.effects, e x = e y) : x = y := by
  apply hc.states.injOn hx hy
  apply FrameTheory.separate (hc.states.mapsTo hx).1.isHermitian
    (hc.states.mapsTo hy).1.isHermitian
  intro A ha
  obtain ⟨e, he, read⟩ := hc.test A ⟨ha.1, complement_density ha⟩
  have h := eq e he
  rw [read x hx, read y hy] at h
  change (C x * A).trace.re = (C y * A).trace.re
  rw [trace_mul_comm (C x) A, trace_mul_comm (C y) A]
  exact h

variable (D)

/-- A stationary scalar output factors through the finite-dimensional
matrix space, regardless of the dimension of the original labels. -/
theorem chart_uniform (hc : Identifies O C)
    (same : ∀ i j t e, readings D i t e = readings D j t e)
    (x : V) (hx : x ∈ O.states) (e : Module.Dual ℝ V) (he : e ∈ O.effects)
    (m : Measurable fun t => e (operator O (interval D 0 t) x)) :
    UniformContinuous fun t => e (operator O (interval D 0 t) x) := by
  obtain ⟨A, _, read⟩ := hc.effect e he
  choose U _ act using fun t => hc.change _ (allowed O (D t))
  refine uniform_of_factorization _ (fun t => ?_) m
    (fun t => (odds A).comp (conjN (U t))) (fun s => C (operator O ((D (-s))⁻¹) x)) ?_
  · have valid := O.valid e he (moves O (allowed O (interval D 0 t)) hx)
    exact (abs_of_nonneg valid.1).trans_le valid.2
  · intro s t
    have h := shift_states D (chart_separates hc) same (-s) t s x hx
    rw [neg_add_cancel] at h
    rw [h, read _ (moves O (allowed _ _) hx), interval, map_mul]
    exact congrArg (odds A) (act t _ (moves O (allowed _ _) hx))

/-- Frame-independent, measurable probabilities are sufficient for one
continuous Hamiltonian implementation across all intervals. -/
theorem realize (hn : 1 ≤ N) (hc : Identifies O C)
    (same : ∀ i j t e, readings D i t e = readings D j t e)
    (m : ∀ x ∈ O.states, ∀ e ∈ O.effects,
      Measurable fun t => e (operator O (interval D 0 t) x)) :
    ∃ W H, Solution O D C W H := by
  have shift := shift_states D (chart_separates hc) same
  have add (s t : ℝ) (x : V) (hx : x ∈ O.states) :
      operator O (interval D 0 (s+t)) x =
        operator O (interval D 0 s) (operator O (interval D 0 t) x) := by
    have h := shift 0 s t _ (moves O (allowed O (interval D 0 t)) hx)
    rw [zero_add] at h
    rw [← h, ← compose D 0 t (s+t), map_mul]
    rfl
  obtain ⟨W,H,herm,cont,unit,group,acts,der⟩ := ContinuousLift.hamiltonian hc hn
    (fun t => operator O (interval D 0 t)) (fun _ => allowed _ _)
    (by intro x _; simp [interval]) add
    (fun x hx e he => (chart_uniform D hc same x hx e he (m x hx e he)).continuous)
  refine ⟨W,H,hc,herm,cont,unit,group,?_,der⟩
  intro a b x hx
  have move := shift a b (-a) x hx
  rw [add_neg_cancel, ← sub_eq_add_neg] at move
  rw [← move]
  exact acts _ _ hx

/-- The converse recovers the original scalar readings, with the
additive phase of the vector implementation invisible. -/
theorem solution_iff (hn : 1 ≤ N) (hc : Identifies O C) :
    (∃ W H, Solution O D C W H) ↔
      (∀ i j t e, readings D i t e = readings D j t e) ∧
      (∀ x ∈ O.states, ∀ e ∈ O.effects,
        Measurable fun t => e (operator O (interval D 0 t) x)) := by
  refine ⟨?_, fun h => realize D hn hc h.1 h.2⟩
  rintro ⟨W,H,s⟩
  constructor
  · rintro i j ⟨a,b⟩ ⟨⟨x,hx⟩,⟨e,he⟩⟩
    obtain ⟨A, _, read⟩ := hc.effect e he
    change e (operator O (interval D (a+i) (b+i)) x) =
      e (operator O (interval D (a+j) (b+j)) x)
    rw [read _ (moves O (allowed O _) hx), read _ (moves O (allowed O _) hx),
      s.implements _ _ x hx, s.implements _ _ x hx, add_sub_add_right_eq_sub,
      add_sub_add_right_eq_sub]
  · intro x hx e he
    obtain ⟨A, _, read⟩ := hc.effect e he
    suffices q : Continuous (fun t => (A * (W t * C x * (W t)ᴴ)).trace.re) by
      apply Continuous.measurable
      apply q.congr
      intro t
      rw [read _ (moves O (allowed _ _) hx), s.implements _ _ x hx, sub_zero]
      rfl
    have cont := s.continuous
    fun_prop
end
end Theory.Clock
