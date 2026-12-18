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

theorem A26.of_trials (floor : A26 s) (g : G)
    (test : ∀ x, ∃ e ∈ s g, e ≤ vac + f x) :
    A26 (fun _ : Unit => range f) :=
  fun _ => TrialBounds.lower_of_trials (floor g) test

theorem A26.of_approximation (floor : A26 s) (g : G)
    (test : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ e ∈ s g, e ≤ vac + f x + ε) :
    A26 (fun _ : Unit => range f) :=
  fun _ => TrialBounds.lower_of_approximation (floor g) test

theorem A26.of_repeatability {prepared : ℝ → ℕ → ℝ → Prop}
    (floor : A26 s) (test : A27 s vac (range f) prepared) :
    A26 (fun _ : Unit => range f) :=
  fun _ => ⟨0,fun _ hx => A27.samples_nonnegative test floor _ hx⟩

theorem A27.trial_comparison {prepared : ℝ → ℕ → ℝ → Prop}
    (test : A27 s vac (range f) prepared) (floor : A26 s)
    {g : G} (reference : vac ∈ s g) (x : X) :
    ∃ e ∈ s g, e ≤ vac + f x :=
  ⟨vac,reference,le_add_of_nonneg_right
    (A27.samples_nonnegative test floor _ (mem_range_self x))⟩
end Theory.Axioms
