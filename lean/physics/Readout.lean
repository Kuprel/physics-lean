import math.ProductOdds
import physics.Axioms
import math.Readout

namespace Theory.Readout
open Matrix ModelOperations Set
noncomputable section

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
  (O : Operations V) (C : V →ₗ[ℝ] Matrix ι ι ℂ)

theorem nonneg (h : Axioms.A3 O C) (x) (hx : x ∈ O.states) (i : ι) :
    0 ≤ (C x i i).re := by
  classical
  obtain ⟨e,he,he'⟩ := h (fun j => if j = i then 1 else 0) (by intro; split <;> simp)
  have h0 := (O.valid e he hx).1
  simpa [he' x hx] using h0

theorem random (h : Axioms.A3 O C) (hc : Circuits O) (s : Finset ι)
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hd : ∀ i ∉ s, p i = 0 ∨ p i = 1) :
    ∃ e ∈ O.effects, ∀ x ∈ O.states, e x = ∑ i, p i * (C x i i).re := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => exact h p (fun i => hd _ (Finset.notMem_empty i))
  | @insert i s _ ih =>
    let q (r : ℝ) (j : ι) := if j = i then r else p j
    have step (r : ℝ) (hr : r = 0 ∨ r = 1) :
        ∃ e ∈ O.effects, ∀ x ∈ O.states, e x = ∑ k, q r k * (C x k k).re := by
      apply ih (q r)
      · intro j
        by_cases hj : j = i
        · rcases hr with rfl|rfl <;> simp [q,hj]
        · simpa [q,hj] using hp j
      · intro j hj
        by_cases hj' : j = i
        · simpa [q,hj'] using hr
        · simpa [q,hj'] using hd j (by simp [hj,hj'])
    obtain ⟨f,hf,ef⟩ := step 0 (Or.inl rfl)
    obtain ⟨g,hg,eg⟩ := step 1 (Or.inr rfl)
    refine ⟨_,hc.mix hf hg (sub_nonneg.mpr (hp i).2) (hp i).1 (sub_add_cancel _ _),?_⟩
    intro x hx
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,ef x hx,eg x hx,
      Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = i <;> simp [q,hk]
    ring

theorem processing (h : Axioms.A3 O C) (hc : Circuits O) : Processing O C := by
  intro g hg p hp
  obtain ⟨e,he,h'⟩ := random O C h hc Finset.univ p hp (by simp)
  exact ⟨_,hc.before g hg e he,fun x hx => h' _ (moves O hg hx)⟩
end
end Theory.Readout
