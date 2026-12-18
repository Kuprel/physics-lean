import math.CauchyGlobal
import math.HyperbolicChart

/-!
# Local coordinates for a first-order system on a bundle

The value type Y can be a family of component labels with no preferred
global frame. A change of frame acts pointwise by the prescribed
coordinate bijections. Differentiation always takes place in a chart.
-/
namespace Theory.CauchyEvolution
noncomputable section
open CausalPatches Set Filter Topology
open Hyperbolic Retarded MaxwellPotential
open scoped ContDiff

variable {M Y ι : Type} [MetricSpace M] [Fintype ι] {S : Slicing M}

structure Chart (S : Slicing M) (Y ι : Type) [Fintype ι] where
  e : OpenPartialHomeomorph M Event
  time : ∀ p ∈ e.source, (e p).1 = S.t p
  frame : Event → Y ≃ (ι → ℝ)
  A : Coeff ι
  smooth : SmoothOn A e.target
  speed : Speed
  scale : HomogeneousSpeed speed
  symbol : ∀ x ∈ e.target, CausalAt A speed x

namespace Chart
variable (C : Chart S Y ι) {p : M} {x : Event} {a : ℝ}

def ConesAt (p : M) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, ∀ a, |a-S.t q| < δ → a ≠ S.t q →
    S.shadow a q ⊆ C.e.source ∧
      Nonempty (NormalCone C.speed a (C.e q) (C.e '' S.shadow a q))

def read (u : M → Y) : Vector ι := fun i x => C.frame x (u (C.e.symm x)) i

def write (v : Vector ι) : M → Y := fun p => (C.frame (C.e p)).symm (fun i => v i (C.e p))

def Represents (P : Law M Y) (f : Vector ι) :=
  ∀ p ∈ C.e.source, ∀ u, P p u ↔
    (∀ i, ContDiffAt ℝ ∞ (C.read u i) (C.e p)) ∧ EvolvesAt C.A f (C.read u) (C.e p)

def trace (u : M → Y) (a : ℝ) (i : ι) (x : Space) := C.read u i (a,x)

def RegularData (a : ℝ) (d : M → Y) :=
  ∀ i, ContDiffOn ℝ ∞ (C.trace d a i) (base C.e.target a)

theorem read_write (v : Vector ι) (hx : x ∈ C.e.target) (i) :
    C.read (C.write v) i =ᶠ[𝓝 x] v i := by
  filter_upwards [C.e.open_target.eventually_mem hx] with y hy
  simp [read,write,C.e.right_inv hy]

theorem read_at (u : M → Y) (hp : p ∈ C.e.source) (i) :
    C.read u i (C.e p) = C.frame (C.e p) (u p) i := by
  simp [read,C.e.left_inv hp]

theorem ext (hp : p ∈ C.e.source) {u v : M → Y}
    (h : ∀ i, C.read u i (C.e p) = C.read v i (C.e p)) : u p = v p := by
  apply (C.frame (C.e p)).injective
  funext i
  rw [← C.read_at u hp,← C.read_at v hp,h]

theorem read_germ (hp : p ∈ C.e.source) {u v : M → Y} (h : u =ᶠ[𝓝 p] v) (i) :
    C.read u i =ᶠ[𝓝 (C.e p)] C.read v i := by
  have t := C.e.symm.continuousAt (C.e.map_source hp) |>.tendsto
  rw [C.e.left_inv hp] at t
  exact (t.eventually h).mono fun y hy => congrArg (fun z => C.frame y z i) hy

variable {P : Law M Y} {f : Vector ι}

theorem local_law (hp : p ∈ C.e.source) (h : C.Represents P f)
    (u v : M → Y) (e : u =ᶠ[𝓝 p] v) (l : P p u) : P p v := by
  obtain ⟨hu,he⟩ := (h p hp u).mp l
  have eq (i) := C.read_germ hp e.symm i
  exact (h p hp v).mpr ⟨fun i => (hu i).congr_of_eventuallyEq (eq i),
    evolves_congr (fun _ _ _ => rfl) (fun _ => rfl) eq he⟩

theorem regular_near (hp : p ∈ C.e.source) (h : C.Represents P f)
    {u : M → Y} (hn : Near P u p) :
    ∀ᶠ x in 𝓝 (C.e p), ∀ i, ContDiffAt ℝ ∞ (C.read u i) x := by
  have t := C.e.symm.continuousAt (C.e.map_source hp) |>.tendsto
  rw [C.e.left_inv hp] at t
  filter_upwards [C.e.open_target.eventually_mem (C.e.map_source hp),t.eventually hn] with x hx he
  have hs := ((h _ (C.e.map_target hx) u).mp he).1
  rw [C.e.right_inv hx] at hs
  exact hs

end Chart

end
end Theory.CauchyEvolution
