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

theorem A26.of_finite (h : ∀ g, (s g).Finite) : A26 s :=
  fun g => (h g).bddBelow

theorem A26.of_compact (h : ∀ g, IsCompact (s g)) : A26 s :=
  fun g => (h g).bddBelow

theorem A26.of_finite_levels {ι : Type*} [Finite ι] (E : G → ι → ℝ) :
    A26 (fun g => range (E g)) :=
  A26.of_finite (fun _ => finite_range _)

/-- One copy and a rule for concatenating two achievable batches suffice.
The rule is required only for copies of the same sample. -/
theorem A27.of_concatenation
    (once : ∀ x ∈ samples, ∃ g : G, a+x ∈ s g ∧ prepared x 1 (a+x) ∧
      ∀ n m e f, e ∈ s g → f ∈ s g → prepared x n e → prepared x m f →
        e + f - a ∈ s g ∧ prepared x (n+m) (e+f-a)) :
    A27 s a samples prepared := by
  intro x hx
  obtain ⟨g,he,hp,add⟩ := once x hx
  have many (n : ℕ) : a + (↑(n+1 : ℕ) : ℝ) * x ∈ s g ∧
      prepared x (n+1) (a + (↑(n+1 : ℕ) : ℝ) * x) := by
    induction n with
    | zero => simpa using And.intro he hp
    | succ n ih =>
      have more := add (n+1) 1 _ _ ih.1 he ih.2 hp
      rw [show a + (↑(n+1 : ℕ) : ℝ) * x + (a+x) - a =
          a + (↑(n+1+1 : ℕ) : ℝ) * x by push_cast; ring] at more
      exact more
  refine ⟨g,fun N ε hε => ⟨N+1, Nat.le_succ _, _, (many N).1, (many N).2, ?_⟩⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le)
    (by positivity))

theorem A27.samples_nonnegative (h : A27 s a samples prepared) (floor : A26 s) :
    ∀ x ∈ samples, 0 ≤ x := by
  intro x hx
  obtain ⟨g,copies⟩ := h x hx
  apply slope_nonnegative (offset := a) (floor g)
  intro N ε hε
  obtain ⟨n,hn,e,he,_,le⟩ := copies N ε hε
  exact ⟨n,hn,e,he,le⟩

theorem A27.additive_iff :
    A27 (fun _ : Unit => Ici a) a samples (fun x n e => e = a + n * x) ↔
    ∀ x ∈ samples, 0 ≤ x := by
  refine ⟨fun h => h.samples_nonnegative (fun _ => bddBelow_Ici),fun h => ?_⟩
  apply A27.of_concatenation
  intro x hx
  refine ⟨(),le_add_of_nonneg_right (h x hx),by simp,?_⟩
  intro n m e f he hf hp hq
  change a ≤ e at he
  change a ≤ f at hf
  refine ⟨show a ≤ e + f - a by linarith, ?_⟩
  change e = a + n * x at hp
  change f = a + m * x at hq
  change e + f - a = a + (↑(n+m : ℕ) : ℝ) * x
  rw [hp,hq,Nat.cast_add]
  ring

/-- Even exact repeatability need not give a lower bound. -/
theorem repeatable_unbounded :
    A27 (fun _ : Unit => univ) 0 univ (fun x n e => e = n * x) ∧
    ¬ A26 (fun _ : Unit => univ) := by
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
    A26 (fun _ : Unit => Ici 0) ∧
    ¬ A27 (fun _ : Unit => Ici 0) 0 {1} (fun _ n e => n = 1 ∧ e = 1) := by
  refine ⟨fun _ => bddBelow_Ici,fun h => ?_⟩
  obtain ⟨g,copies⟩ := h 1 rfl
  obtain ⟨n,hn,_,_,⟨h1,_⟩,_⟩ := copies 2 1 one_pos
  omega

end Theory.Axioms
