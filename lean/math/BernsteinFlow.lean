import math.BernsteinTests
import math.WilsonForms

/-!
# Spectral readings of a bounded reflection-positive flow

Time translation of a finite sum of observables gives all signed
differences with the correct sign. The same holds for observations
injected at half of each starting time.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Real Set Filter Topology WilsonHankel

open WilsonForms
variable {X Z : Type}

theorem pull_pair (K : X → X → ℝ) (f : Z → X)
    (x y : WilsonForms.Combo Z) :
    pair K (x.map f) (y.map f) = pair (fun i j => K (f i) (f j)) x y := by
  induction x with
  | sub s a t ih jh => rw [WilsonForms.Combo.map,left,left,ih,jh]
  | atom u =>
    induction y with
    | atom v => rfl
    | sub s a t ih jh => rw [show (s.sub a t).map f = (s.map f).sub a (t.map f) by rfl,right,right,ih,jh]

theorem flow_positive (D : Flow X) (K : ℝ → Z → Z → ℝ)
    (c : ∀ u v t, 0 < t → ContinuousAt (fun r => K r u v) t)
    (e : ∀ b : ℝ, 0 < b → ∃ f : Z → X, ∀ t, 0 ≤ t → ∀ u v, D.K t (f u) (f v) = K (t+b) u v)
    (x : WilsonForms.Combo Z) : Positive (fun t => pair (K t) x x) := by
  refine positive_of_drops ?_ fun t p => pair_tendsto (K t)
    (B:=K) (fun i j => (c i j t p).tendsto) x x
  intro b p d q
  obtain ⟨f,a⟩ := e b p
  have k : (fun i : ℕ => pair (K (i*d+b)) x x) = D.diag d (x.map f) := by
    funext i
    rw [Flow.diag,Flow.read,pull_pair]
    simp only [a ((i:ℝ)*d) (by positivity)]
  rw [k]
  exact D.diagonal_drops q _

theorem pair_test {ι : Type} (s : Finset ι) (a : ι → ℝ) (K : ι → X → X → ℝ)
    (x y : WilsonForms.Combo X) :
    pair (fun u v => ∑ i ∈ s, a i * K i u v) x y =
      ∑ i ∈ s, a i * pair (K i) x y := by
  induction x with
  | sub u b v ih jh =>
    simp only [left,ih,jh,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,mul_left_comm b]
  | atom u =>
    induction y with
    | atom v => rfl
    | sub r b w ih jh =>
      simp only [right,ih,jh,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,mul_left_comm b]

theorem pair_difference (K H : X → X → ℝ) (x y : WilsonForms.Combo X) :
    pair (fun u v => K u v-H u v) x y = pair K x y - pair H x y := by
  induction x with
  | sub u b v ih jh =>
    rw [left,left,left,ih,jh]
    ring
  | atom u =>
    induction y with
    | atom v => rfl
    | sub r b w ih jh =>
      rw [right,right,right,ih,jh]
      ring

end
end Theory.LaplaceTests
