import math.SchwingerWindows
import physics.SchwingerProfiles

/-!
# Independent shifts of four ordered probes

Record actual support intervals and their strict separations. Recenter
each probe in its own slab. The three gaps in the chain are the three
separations plus the independent displacements of successive probes.
-/
namespace Theory.SchwingerWindows
open Filter Topology
open BulkDistribution (Plane Test)
open PlaneReflection (θ reflect)
open ChainFields (sources)
open ThreePackets (shift)
open SchwingerProfiles (Profile Gaps positions cumulant)
open SmearFourth (Weak)
noncomputable section

variable (b : Window)

variable {t : ℝ} (ht : Weak t)

def correlation (s : Gaps) := (SchwingerDefect.connected ht (move b.f s) : ℂ)

theorem match_gaps (s : Gaps) :
    cumulant (profile b) ht (s + gap b) = correlation b ht s := by
  unfold cumulant correlation
  rw [placed]
  exact congrArg Complex.ofReal (SchwingerBoxes.translated ht (move b.f s) (-finish b,0))

theorem actual : cumulant (profile b) ht (gap b) = (SchwingerDefect.connected ht b.f : ℂ) := by
  simpa only [zero_add,correlation,origin] using match_gaps b ht 0

theorem continuation : SchwingerTube.Continues (correlation b ht) :=
  ((SchwingerProfiles.analytic (profile b) ht).delay (fun i => (strict b i).le)).congr
    fun s _ => match_gaps b ht s

variable (hs : 2*t ≤ UniformClustering.radius)
include hs in
theorem detect : ∃ b : Window, (∀ i, HasCompactSupport ⇑(b.f i)) ∧
    (∀ i z, 0 ≤ b.f i z) ∧ SchwingerDefect.connected ht b.f < 0 := by
  obtain ⟨a,p⟩ := SchwingerBoxes.detect ht hs
  let σ := Tuple.sort a.center
  have m : StrictMono (a.center ∘ σ) := (Tuple.monotone_sort a.center).strictMono_of_injective
    (a.distinct.comp σ.injective)
  let b : Window := {
    f := a.f ∘ σ
    start := fun i => a.center (σ i) - a.rad
    width := fun _ => a.rad + a.rad
    pos := fun _ => add_pos a.pos a.pos
    located := by
      intro i z h
      obtain ⟨l,u⟩ := abs_le.mp (a.near (σ i) z h)
      constructor <;> linarith
    order := by
      intro i j h
      linarith only [a.gap (σ i) (σ j) (m h)] }
  refine ⟨b,fun i => a.compact (σ i),fun i => a.nonneg (σ i),?_⟩
  change SchwingerDefect.connected ht (a.f ∘ σ) < 0
  rwa [SchwingerBoxes.permute]

open FiniteIdentity (Distribution Moments Represents)
open SchwingerUniqueness (FullSupport)

/-- Both the raw gap variables and the added displacements have a
unique boundary with full support. No extra positive shift is needed. -/
theorem edges (h : SchwingerDefect.connected ht b.f < 0) :
    Detected (cumulant (profile b) ht) ∧ Detected (correlation b ht) := by
  have a := SchwingerProfiles.analytic (profile b) ht
  have w : cumulant (profile b) ht (gap b) ≠ 0 := by
    rw [actual]
    exact Complex.ofReal_ne_zero.mpr h.ne
  obtain ⟨s,p,n⟩ := a.shift_nonzero (strict b) w
  rw [match_gaps] at n
  exact ⟨detected a (strict b) w,detected (continuation b ht) p n⟩

end
end Theory.SchwingerWindows
