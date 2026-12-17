import FromAxioms.ArakiEntropy
import FromAxioms.ScalarPlaneCut
import FromAxioms.PatchCovariance
import FromAxioms.DiagonalQNEC

/-!
# Local null entropy inequality for the scalar mass shell

The scalar vacuum, translation spectrum and relative modular logarithms
are constructed. The midpoint argument uses the relative cocycles
for arbitrary input states. A family of one-particle splittings specifies how the
transverse patches sit in the common scalar representation. The energy
term is the one-sided first moment of the supplied flux.
-/
namespace FromAxioms.ScalarPlane
noncomputable section
open CutEntropy RelativeGraph MeasureTheory Filter Topology Real Set
open scoped InnerProductSpace ClosedSubmodule

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {m : ℝ} {D : Set H}

abbrev State (D : Set H) := RelativeGraph.States (ScalarPlane.States D)

/-- The single reference-product condition on the scalar mass shell. -/
def Locality (m : ℝ) : Prop :=
  NullPatch.AtOrigin (vacuum m) (vacuum m) (standard m).product

theorem locality (m : ℝ) : Locality m :=
  NullPatch.at_origin (vacuum m) (vacuum m) (standard m).product

namespace Split
variable (q : Split m D) (x : State D)

def Ω := q.product.pair (vacuum m).Ω (vacuum m).Ω

def law (t : ℝ) := Araki.law (q.left t).commutant x.val q.Ω

def entropy (t : ℝ) := ∫ p, p ∂q.law x t

def Earlier := ∃ l < 0, Integrable (fun p => p) (q.law x l)

theorem logarithm (t : ℝ) :
    (FiniteAt (q.left t) q.Ω x.val ↔ Integrable (fun p => p) (q.law x t)) ∧
    (FiniteAt (q.left t) q.Ω x.val →
      NullPatch.entropy (vacuum m) (vacuum m) q.product x t = q.entropy x t) :=
  Araki.logarithm (NullPatch.cyclic (vacuum m) (vacuum m) q.product t)
    (NullPatch.norm_vacuum (vacuum m) (vacuum m) q.product) x.property

theorem agree (i : q.Earlier x) :
    NullPatch.entropy (vacuum m) (vacuum m) q.product x =ᶠ[𝓝 0] q.entropy x := by
  obtain ⟨l,hl,j⟩ := i
  have f := (q.logarithm x l).1.mpr j
  filter_upwards [lt_mem_nhds hl] with t ht
  exact (q.logarithm x t).2 (f.shrink (NullPatch.norm_vacuum (vacuum m) (vacuum m) q.product) x.property
    (NullPatch.cyclic (vacuum m) (vacuum m) q.product t) (NullPatch.growing (vacuum m) (vacuum m) q.product (le_of_lt ht)))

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

def regular (μ : Measure X) (B : ℝ → Set X) (T : ℝ → X → ℝ)
    (Q : ℝ → Split m D) (x : State D) (A : ℝ) :=
  IntegrableOn (T 0) (B A) μ ∧ Continuous (NullPatch.flux μ B T A) ∧
    (∃ u > 0, IntegrableOn (NullPatch.flux μ B T A) (Ioi u) ∧
      IntegrableOn (fun t => t * NullPatch.flux μ B T A t) (Ioi u)) ∧
    (Q A).Earlier x

def subtractedEntropy (μ : Measure X) (B : ℝ → Set X) (T : ℝ → X → ℝ)
    (Q : ℝ → Split m D) (x : State D) (ℏ : ℝ) (k : ℝ → ℝ) (A : ℝ) :=
  subtracted ℏ (k A) (NullPatch.flux μ B T A) ((Q A).entropy x)

theorem to_graph {A : ℝ} (d : regular μ B T Q x A) :
    IntegrableOn (T 0) (B A) μ ∧ Continuous (NullPatch.flux μ B T A) ∧
    (∃ u > 0, IntegrableOn (NullPatch.flux μ B T A) (Ioi u) ∧
      IntegrableOn (fun t => t * NullPatch.flux μ B T A t) (Ioi u)) ∧
    (∃ l < 0, Integrable ((NullPatch.graphs (vacuum m) (vacuum m)
      (Q A).product).deficit x l) spectralMeasure) := by
  obtain ⟨a,b,c,l,hl,i⟩ := d
  exact ⟨a,b,c,l,hl,((Q A).logarithm x l).1.mpr i⟩

theorem same_variation {A : ℝ} (d : regular μ B T Q x A) (ℏ : ℝ) (k : ℝ → ℝ) :
    curvature (NullPatch.difference (vacuum m) (vacuum m) μ B T
      (fun a => (Q a).product) x ℏ k A) =ᶠ[𝓝[>] (0:ℝ)]
      curvature (subtractedEntropy μ B T Q x ℏ k A) := by
  have e := (Q A).agree x d.2.2.2
  have n : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  filter_upwards [(e.and (n.eventually e)).filter_mono nhdsWithin_le_nhds] with h hh
  simp only [curvature,NullPatch.difference,subtractedEntropy,subtracted,
    e.self_of_nhds,hh.1,hh.2]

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
end FromAxioms.ScalarPlane
