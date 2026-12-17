import FromAxioms.ReferenceLocality
import FromAxioms.PatchFlux

/-!
# The local entropy inequality in a transverse product representation

The state can be entangled across the transverse decomposition.
Only one earlier entropy must be finite. The relative modular
powers are implemented by local unitaries for every state.
-/
namespace FromAxioms.NullPatch
noncomputable section
open WedgeCorrelation WeylVacuum CutEntropy RelativeGraph MeasureTheory Filter Topology Real Set
open scoped InnerProductSpace ClosedSubmodule

variable {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S D : Spectrum} (V : Vacuum S H) (R : Vacuum D G) (P : Product H G E)

def entropy (x : States E) := (graphs V R P).entropy spectralMeasure x

theorem midpoint (x : States E) {h : ℝ} (hh : 0 ≤ h)
    (i : Integrable ((graphs V R P).deficit x (-h)) spectralMeasure) :
    2*entropy V R P x 0 ≤ entropy V R P x (-h) + entropy V R P x h :=
  graph_midpoint V R P x hh i

theorem near (x : States E) {l : ℝ} (hl : l < 0)
    (i : Integrable ((graphs V R P).deficit x l) spectralMeasure) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 2*entropy V R P x 0 ≤ entropy V R P x (-h) + entropy V R P x h := by
  obtain ⟨_,_,_,later⟩ := finite_recovery (A:=left V R P) (growing V R P) _
    (norm_vacuum V R P) (cyclic V R P) x _ i
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (neg_pos.mpr hl) :
    ∀ᶠ t in 𝓝 (0:ℝ), t < -l).filter_mono nhdsWithin_le_nhds] with h hp hs
  exact midpoint V R P x (le_of_lt hp) (later (-h) (by linarith)).1

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {m : Measure X} {z : X} {B : ℝ → Set X}

def flux (m : Measure X) (B : ℝ → Set X) (T : ℝ → X → ℝ) (A t : ℝ) :=
  ∫ y in B A, T t y ∂m

def difference (m : Measure X) (B : ℝ → Set X) (T : ℝ → X → ℝ)
    (Q : ℝ → Product H G E) (x : States E) (ℏ : ℝ) (k : ℝ → ℝ) (A : ℝ) :=
  subtracted ℏ (k A) (flux m B T A) (entropy V R (Q A) x)

theorem qnec (Q : ℝ → Product H G E) (x : States E) (ℏ : ℝ) (k : ℝ → ℝ)
    (b : Patches m z B) {T : ℝ → X → ℝ} (ht : ContinuousAt (T 0) z)
    (data : ∀ᶠ A in 𝓝[>] (0:ℝ), IntegrableOn (T 0) (B A) m ∧
      Continuous (flux m B T A) ∧
      (∃ u > 0, IntegrableOn (flux m B T A) (Ioi u) ∧
        IntegrableOn (fun t => t * flux m B T A t) (Ioi u)) ∧
      (∃ l < 0, Integrable ((graphs V R (Q A)).deficit x l) spectralMeasure))
    {c : ℝ} (hc : 2*π*T 0 z/ℏ < c) :
    ∀ᶠ A in 𝓝[>] (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
      curvature (difference V R m B T Q x ℏ k A) h / A < c := by
  apply upper_qnec (D:=fun A => entropy V R (Q A) x) (F:=flux m B T) b ht _ hc
  filter_upwards [data] with A ha
  obtain ⟨it,cf,⟨u,hu,i,j⟩,l,hl,fin⟩ := ha
  exact ⟨it,cf,rfl,subtracted_boost hu cf i j ℏ (k A) _,near V R (Q A) x hl fin⟩

end
end FromAxioms.NullPatch
