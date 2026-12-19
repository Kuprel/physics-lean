import physics.SampleBounds
import math.TrialBounds

/-!
# Applying the spectral bound to a range of trial energies

A generator that bounds a family of trials suffices. A separate route
uses reproducibility of the specified samples, which permits different
generators for different samples. Neither argument assumes a closed spectrum.
-/
namespace Theory.Axioms
open Set

variable {G X : Type*} {s : G → Set ℝ} {vac : ℝ} {f : X → ℝ}

theorem A24.of_trials (floor : A24 s) (g : G)
    (test : ∀ x, ∃ e ∈ s g, e ≤ vac + f x) :
    A24 (fun _ : Unit => range f) :=
  fun _ => TrialBounds.lower_of_trials (floor g) test

theorem A24.of_approximation (floor : A24 s) (g : G)
    (test : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ e ∈ s g, e ≤ vac + f x + ε) :
    A24 (fun _ : Unit => range f) :=
  fun _ => TrialBounds.lower_of_approximation (floor g) test

theorem A24.of_repeatability {prepared : ℝ → ℕ → ℝ → Prop}
    (floor : A24 s) (test : A25 s vac (range f) prepared) :
    A24 (fun _ : Unit => range f) :=
  fun _ => ⟨0,fun _ hx => A25.samples_nonnegative test floor _ hx⟩

theorem A25.trial_comparison {prepared : ℝ → ℕ → ℝ → Prop}
    (test : A25 s vac (range f) prepared) (floor : A24 s)
    {g : G} (reference : vac ∈ s g) (x : X) :
    ∃ e ∈ s g, e ≤ vac + f x :=
  ⟨vac,reference,le_add_of_nonneg_right
    (A25.samples_nonnegative test floor _ (mem_range_self x))⟩
end Theory.Axioms
