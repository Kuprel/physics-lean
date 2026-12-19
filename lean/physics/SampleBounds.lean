import physics.Axioms
import math.RepeatedSamples

/-!
# Spectral bounds and preparation of repeated samples

Finiteness or compactness supplies the energy bound. Closure of
achievable totals under concatenating trials supplies repeatability.
Neither is automatic for arbitrary sets and preparation relations.
-/
namespace Theory.Axioms
open Set RepeatedSamples

variable {G : Type*} {s : G → Set ℝ} {a : ℝ} {samples : Set ℝ}
  {prepared : ℝ → ℕ → ℝ → Prop}

theorem A24.of_finite (h : ∀ g, (s g).Finite) : A24 s :=
  fun g => (h g).bddBelow

theorem A24.of_compact (h : ∀ g, IsCompact (s g)) : A24 s :=
  fun g => (h g).bddBelow

theorem A24.of_finite_levels {ι : Type*} [Finite ι] (E : G → ι → ℝ) :
    A24 (fun g => range (E g)) :=
  A24.of_finite (fun _ => finite_range _)

/-- Only the operation of adding one more copy is required. -/
theorem A25.of_successor
    (once : ∀ x ∈ samples, ∃ g : G, a+x ∈ s g ∧ prepared x 1 (a+x) ∧
      ∀ n e, e ∈ s g → prepared x n e → e+x ∈ s g ∧ prepared x (n+1) (e+x)) :
    A25 s a samples prepared := by
  intro x hx
  obtain ⟨g,he,hp,step⟩ := once x hx
  have batches := approaches_of_succ (a := a) (x := x)
    (R := fun n e => e ∈ s g ∧ prepared x n e) ⟨he,hp⟩ (fun n e h => step n e h.1 h.2)
  exact ⟨g,by simpa only [Approaches,and_assoc] using batches⟩

/-- One copy and a rule for concatenating two achievable batches suffice.
The rule is required only for copies of the same sample. -/
theorem A25.of_concatenation
    (once : ∀ x ∈ samples, ∃ g : G, a+x ∈ s g ∧ prepared x 1 (a+x) ∧
      ∀ n m e f, e ∈ s g → f ∈ s g → prepared x n e → prepared x m f →
        e + f - a ∈ s g ∧ prepared x (n+m) (e+f-a)) :
    A25 s a samples prepared := by
  apply A25.of_successor
  intro x hx
  obtain ⟨g,he,hp,add⟩ := once x hx
  refine ⟨g,he,hp,fun n e h p => ?_⟩
  simpa only [show e + (a+x) - a = e+x by ring] using add n 1 e _ h he p hp

/-- Check the tail of the actually prepared totals for each sample.
There is no condition on unused spectral values or on short batches. -/
theorem A25.samples_nonnegative_of_tail (h : A25 s a samples prepared)
    (lower : ∀ x ∈ samples, ∀ g, NoLinearLoss (fun n e => e ∈ s g ∧ prepared x n e) a) :
    ∀ x ∈ samples, 0 ≤ x := by
  intro x hx
  obtain ⟨g,copies⟩ := h x hx
  apply Approaches.nonnegative _ (lower x hx g)
  simpa only [Approaches,and_assoc] using copies

theorem A25.samples_nonnegative (h : A25 s a samples prepared) (floor : A24 s) :
    ∀ x ∈ samples, 0 ≤ x := by
  apply h.samples_nonnegative_of_tail
  intro x _ g
  obtain ⟨L,hL⟩ := floor g
  exact noLinearLoss_of_floor (L := L) fun _ _ he => hL he.1

theorem A25.additive_iff :
    A25 (fun _ : Unit => Ici a) a samples (fun x n e => e = a + n * x) ↔
    ∀ x ∈ samples, 0 ≤ x := by
  refine ⟨fun h => h.samples_nonnegative (fun _ => bddBelow_Ici),fun h => ?_⟩
  apply A25.of_concatenation
  intro x hx
  refine ⟨(),le_add_of_nonneg_right (h x hx),by simp,?_⟩
  intro n m e f he hf hp hq
  change a ≤ e at he
  change a ≤ f at hf
  refine ⟨show a ≤ e + f - a by linarith, ?_⟩
  change e = a + n * x at hp
  change f = a + m * x at hq
  rw [hp,hq,Nat.cast_add]
  ring

/-- The tail hypothesis is strictly weaker than any absolute floor,
even on prepared totals. At the square sizes m² the permitted loss m
is unbounded, while the loss per copy tends to zero. -/
theorem unbounded_sublinear_batches :
    let batches := fun (_ : ℝ) (n : ℕ) (e : ℝ) => ∃ m : ℕ, n = m^2 ∧ e = -(m : ℝ)
    A25 (fun _ : Unit => univ) 0 {0} batches ∧
      NoLinearLoss (batches 0) 0 ∧ ¬ BddBelow {e | ∃ n, batches 0 n e} := by
  intro batches
  refine ⟨?_,?_,?_⟩
  · rintro x (rfl : x = 0)
    refine ⟨(),fun N ε hε => ⟨N^2,by nlinarith,-(N : ℝ),mem_univ _,⟨N,rfl,rfl⟩,?_⟩⟩
    exact (neg_nonpos.mpr (Nat.cast_nonneg N)).trans (by positivity)
  · intro δ hδ
    obtain ⟨M,hM⟩ := exists_nat_gt (1 / δ)
    refine ⟨M^2,?_⟩
    rintro n hn e ⟨m,rfl,rfl⟩
    have le : M ≤ m := by nlinarith
    have h : 1 / δ < (m : ℝ) := hM.trans_le (by exact_mod_cast le)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hδ).mp h).le
      (Nat.cast_nonneg (α := ℝ) m)]
  · rintro ⟨L,hL⟩
    obtain ⟨m,hm⟩ := exists_nat_gt (-L)
    exact (show -(m : ℝ) < L by linarith).not_ge
      (show L ≤ -(m : ℝ) from hL ⟨m^2,m,rfl,rfl⟩)

/-- Even exact repeatability need not give a lower bound. -/
theorem repeatable_unbounded :
    A25 (fun _ : Unit => univ) 0 univ (fun x n e => e = n * x) ∧
    ¬ A24 (fun _ : Unit => univ) := by
  constructor
  · exact fun x _ => ⟨(),fun N ε hε => ⟨N,le_rfl,_,mem_univ _,rfl,by
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (by positivity)⟩⟩
  · intro h
    obtain ⟨L,hL⟩ := h ()
    exact (sub_lt_self L one_pos).not_ge (hL (mem_univ (L-1)))

/-- A single successful trial in a nonnegative spectrum does not give
access to two copies. -/
theorem bounded_single_trial :
    A24 (fun _ : Unit => Ici 0) ∧
    ¬ A25 (fun _ : Unit => Ici 0) 0 {1} (fun _ n e => n = 1 ∧ e = 1) := by
  refine ⟨fun _ => bddBelow_Ici,fun h => ?_⟩
  obtain ⟨g,copies⟩ := h 1 rfl
  obtain ⟨n,hn,_,_,⟨h1,_⟩,_⟩ := copies 2 1 one_pos
  omega

end Theory.Axioms
