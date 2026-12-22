import math.ScalarPlaneQNEC
import physics.DiagonalQNEC

/-!
# Local null entropy inequality for the scalar mass shell

The scalar vacuum, translation spectrum and relative modular logarithms
are constructed. The midpoint argument uses the relative cocycles
for arbitrary input states. A family of one-particle splittings specifies how the
transverse patches sit in the common scalar representation. The energy
term is the one-sided first moment of the supplied flux.
-/
namespace Theory.ScalarPlane
noncomputable section
open CutEntropy RelativeGraph MeasureTheory Filter Topology Real Set
open scoped InnerProductSpace ClosedSubmodule

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {m : ℝ} {D : Set H}

theorem locality (m : ℝ) : Locality m :=
  NullPatch.at_origin (vacuum m) (vacuum m) (standard m).product

namespace Split
variable (q : Split m D) (x : State D)

theorem midpoint {h : ℝ} (hh : 0 ≤ h)
    (i : Integrable (fun v => v) (q.law x (-h))) :
    2*q.entropy x 0 ≤ q.entropy x (-h) + q.entropy x h := by
  have a := (q.logarithm x (-h)).1.mpr i
  have b (t) (ht : -h ≤ t) := (q.logarithm x t).2
    (a.shrink (NullPatch.norm_vacuum (vacuum m) (vacuum m) q.product) x.property
      (NullPatch.cyclic (vacuum m) (vacuum m) q.product t) (NullPatch.growing (vacuum m) (vacuum m) q.product ht))
  rw [← b 0 (neg_nonpos.mpr hh),← b (-h) le_rfl,← b h (by linarith)]
  exact NullPatch.midpoint (vacuum m) (vacuum m) q.product x hh a

end Split

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : ℝ → Set X}
    {T : ℝ → X → ℝ} {Q : ℝ → Split m D} {x : State D}

theorem qnec [TopologicalSpace X] {z : X}
    (ℏ : ℝ) (k : ℝ → ℝ) (b : Patches μ z B) (ht : ContinuousAt (T 0) z)
    (d : ∀ᶠ A in 𝓝[>] (0:ℝ), regular μ B T Q x A) {c : ℝ} (hc : 2*π*T 0 z/ℏ < c) :
    ∀ᶠ A in 𝓝[>] (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
      curvature (subtractedEntropy μ B T Q x ℏ k A) h / A < c := by
  have r := NullPatch.qnec (vacuum m) (vacuum m) (fun a => (Q a).product) x ℏ k b ht
    (d.mono fun _ h => to_graph h) hc
  filter_upwards [d,r] with A ha h
  filter_upwards [same_variation ha ℏ k,h] with t e l
  rw [← e]
  exact l

theorem diagonal_qnec [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsLocallyFiniteMeasure μ] (v : VitaliFamily μ)
    (α β : Measure (X × X)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (x : State D) (ℏ : ℝ) (T : ℝ → X → ℝ) :
    ∀ᵐ z ∂μ, ∀ (B : ℝ → Set X) (Q : ℝ → Split m D) (k : ℝ → ℝ),
      Patches μ z B → (∀ᶠ A in 𝓝[>] (0:ℝ), B A ∈ v.setsAt z) → ContinuousAt (T 0) z →
      (∀ᶠ A in 𝓝[>] (0:ℝ), regular μ B T Q x A) →
      (∀ᶠ A in 𝓝[>] (0:ℝ), Tendsto (curvature (subtractedEntropy μ B T Q x ℏ k A))
        (𝓝[>] 0) (𝓝 (α.real (B A ×ˢ B A) - β.real (B A ×ˢ B A)))) →
      diagonalDensity μ α z - diagonalDensity μ β z ≤ 2*π*T 0 z/ℏ := by
  filter_upwards [NullPatch.diagonal_qnec (vacuum m) (vacuum m) v α β x ℏ T]
    with z h B Q k b s ht d dd
  apply h B (fun a => (Q a).product) k b s ht (d.mono fun _ ha => to_graph ha)
  filter_upwards [d,dd] with A ha l
  exact l.congr' (same_variation ha ℏ k).symm

end
end Theory.ScalarPlane
