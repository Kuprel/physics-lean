import FromAxioms.SignalCompatibility

/-!
# One connected boundary for the field and the ordered windows

The sharp field integral agrees with the slab continuation on the
whole product of lower half-planes. This identifies its joint boundary
on arbitrary Schwartz tests in all seven displacement variables.
-/
namespace FromAxioms.SignalBoundary
open Set Filter Topology MeasureTheory
open HeatWords (domain)
open HeatBoundary (lower)
open FiniteTube (axis)
open SchwingerWindows (Window)
open SchwingerMoving (Space Test Joint)
open SchwingerProfiles (Gaps)
open SchwingerMultitime (displaced setup shifted Represents spacetime)
open SchwingerParameters (tube)
open SignalCompatibility (W)
open SmearFourth (Weak)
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
        simpa only [path,if_neg k] using q j (by simp [k,hj])
      have e : path (z i) = z := by
        funext j
        by_cases k : j = i <;> simp [path,k]
      simpa only [Function.comp_apply,e] using l (p i)
  exact fun z p => step Finset.univ z p (by simp)

variable {t : ℝ} {ht : Weak t} (A : ScalarTransfer.Model ht) (b : Window)

theorem equality (x : Space) :
    EqOn (W A b x) (tube ht (setup b) (shifted b x)) (domain (Fin 3)) :=
  identity (fun Z d _ h => SignalCompatibility.analytic A b x Z d h)
    (SchwingerParameters.regular ht _ _).analytic (fun s p =>
      (SignalCompatibility.euclidean A b x s p).trans (SchwingerMultitime.euclidean ht b x s p).symm)

theorem regular (x : Space) : SchwingerUniqueness.Regular (W A b x) := by
  obtain ⟨c,d,B,p,g⟩ := SchwingerParameters.regular ht (setup b) (shifted b x)
  refine ⟨c.congr (equality A b x),d,B,p,fun z y h u m => ?_⟩
  have e : z ∈ domain (Fin 3) := fun i => neg_pos.mp (h.trans_le (m i))
  rw [equality A b x e]
  exact g z y h u m

theorem boundary (f : Test) :
    Tendsto (fun y => ∫ x : Space, ∫ u : Gaps, f (x,u) * W A b x (FiniteEdge.point y u))
      (𝓝[>] 0) (𝓝 (spacetime ht b f)) := by
  refine (SchwingerMoving.boundary ht (setup b) (SchwingerWindows.profile b).f f).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have e (x : Space) (u : Gaps) := equality A b x (FiniteEdge.mem hy u)
  simp only [e,shifted]

include A in
theorem represents : Represents ht b (spacetime ht b) :=
  ⟨W A b,regular A b,SignalCompatibility.euclidean A b,boundary A b⟩

end
end FromAxioms.SignalBoundary
