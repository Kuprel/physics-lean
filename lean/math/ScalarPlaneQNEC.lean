import math.ArakiEntropy
import math.ScalarPlaneCut
import math.PatchCovariance
import math.TransverseMeasure
import math.PatchQNEC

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

abbrev State (D : Set H) := RelativeGraph.States (ScalarPlane.States D)

/-- The single reference-product condition on the scalar mass shell. -/
def Locality (m : ℝ) : Prop :=
  NullPatch.AtOrigin (vacuum m) (vacuum m) (standard m).product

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

end
end Theory.ScalarPlane
