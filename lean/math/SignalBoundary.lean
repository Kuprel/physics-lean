import math.SignalWindow

/-!
# One connected boundary for the field and the ordered windows

The sharp field integral agrees with the slab continuation on the
whole product of lower half-planes. This identifies its joint boundary
on arbitrary Schwartz tests in all seven displacement variables.
-/
namespace Theory.SignalBoundary
open Set Filter Topology MeasureTheory
open HeatWords (domain)
open HeatBoundary (lower)
open FiniteTube (axis)
open SchwingerWindows (Window)
open SchwingerMoving (Space Test Joint)
open SchwingerProfiles (Gaps)
open SchwingerMultitime (displaced setup shifted)

noncomputable section
variable {ι : Type} [Fintype ι]

/-- The coordinate argument in FiniteIdentity.identity needs only
analyticity on lines for the first function. -/
theorem identity {W V : (ι → ℂ) → ℂ} (a : ∀ Z : ℂ → (ι → ℂ),
    Differentiable ℂ Z → ∀ w, Z w ∈ domain ι → DifferentiableAt ℂ (W ∘ Z) w)
    (b : DifferentiableOn ℂ V (domain ι))
    (h : ∀ s : ι → ℝ, (∀ i, 0 < s i) → W (axis s) = V (axis s)) :
    EqOn W V (domain ι) := by
  classical
  have step (S : Finset ι) (z : ι → ℂ) (p : z ∈ domain ι)
      (q : ∀ i, i ∉ S → ∃ s : ℝ, 0 < s ∧ z i = PacketUniqueness.axis s) :
      W z = V z := by
    induction S using Finset.induction_on generalizing z with
    | empty =>
      choose s hs e using fun i => q i (Finset.notMem_empty i)
      rw [show z = axis s from funext e]
      exact h s hs
    | @insert i S hi ih =>
      let path := fun w : ℂ => fun j : ι => if j = i then w else z j
      have d : Differentiable ℂ path := by
        apply differentiable_pi.mpr
        intro j
        by_cases k : j = i <;> simp [path,k]
      have m : MapsTo path lower (domain ι) := by
        intro w hw j
        unfold path
        split
        · exact hw
        · exact p j
      have l : EqOn (W ∘ path) (V ∘ path) lower := by
        refine PacketUniqueness.identity (fun w hw => (a path d w (m hw)).differentiableWithinAt)
          (b.comp d.differentiableOn m) (fun s hs => ih _ (m (PacketUniqueness.below hs)) ?_)
        intro j hj
        by_cases k : j = i
        · exact ⟨s,hs,by simp [path,k]⟩
        simpa only [path,ite_eq_right k] using q j (by simp [k,hj])
      have e : path (z i) = z := by
        funext j
        by_cases k : j = i <;> simp [path,k]
      simpa only [Function.comp_apply,e] using l (p i)
  exact fun z p => step Finset.univ z p (by simp)

end
end Theory.SignalBoundary
