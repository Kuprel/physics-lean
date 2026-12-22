import math.SlabDistances
import math.SlabViolation

/-!
# Passing the measured profile to the diffusion limit

The integer rounding and the one-step offset disappear at fixed
difference order. The response scale and the order are chosen before
sending time to infinity.
-/
namespace Theory.SlabDifference
noncomputable section
set_option autoImplicit false

open Filter Topology WilsonInvariant.Data

def scale (k : ℕ) (m : ℝ) := 4*(k:ℝ)^2*m

variable {X : Type*} {l : Filter X} {T Y V : X → ℝ} {m : ℝ}
  {u : X → ℕ → ℝ} (h : Tendsto T l atTop)
include h in
theorem samples_limit
    (r : ∀ {S : X → ℕ} {d : ℝ}, Tendsto (fun x => (S x:ℝ)^2/T x) l (𝓝 d) →
      Tendsto (fun x => u x (S x)/Y x) l (𝓝 (1-shape (m*d))))
    {k : ℕ} (p : 0 < k) (j : ℕ) :
    Tendsto (fun x => measured (spanAt k (T x)) (u x) j/Y x) l (𝓝 (profile (scale k m) j)) := by
  obtain ⟨a,b,c⟩ := distances h k p j
  have e := ((r a).add (r c)).sub ((r b).const_mul 2)
  have w (d : ℝ) : m*(d^2*(4*(k:ℝ)^2)) = d^2*scale k m := by unfold scale; ring
  simp only [w] at e
  convert e using 2
  · unfold measured
    ring
  unfold profile sample
  ring
include h in
theorem signal_limit (t : ∀ x, 0 < T x)
    (v : Tendsto (fun x => T x*V x/Y x) l (𝓝 (7/6*m))) (k : ℕ) :
    Tendsto (fun x => ((spanAt k (T x)+1:ℕ):ℝ)^2*(2*V x)/Y x)
      l (𝓝 (7/3*scale k m)) := by
  have e := ((count_limit h k).mul v).const_mul 2
  rw [show 2*(4*(k:ℝ)^2*(7/6*m)) = 7/3*scale k m by unfold scale; ring] at e
  apply e.congr
  intro x
  have q := t x
  field_simp

end
end Theory.SlabDifference
