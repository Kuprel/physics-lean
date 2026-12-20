import math.CylinderClock
import math.EventFeedbackReadout

/-!
# A stress calculation on the two scalar sectors

Use dimensions 3 and 4 and the common time unit 1/4. The rest clock
tracks proper time, the other clock conformal time. The stress uses
the Stone generator at each evolved vector and a volume derivative at
fixed vector. The metric response is still a separate assumption.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open PacketFamily EventGeometry.Feedback
open scoped InnerProductSpace

structure Model (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  pack : ℕ → Option Site → H
  gram : ∀ p i j, ⟪pack p i, pack p j⟫_ℂ = gramValue p i j

def bulkModel : Model Interior := ⟨interior,interior_gram⟩
def boundaryModel : Model Boundary := ⟨boundary,boundary_gram⟩

namespace Model
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : Model H)

def step (p : ℕ) := flow (stationary (B.gram p))
def vector (p : ℕ) (s : Spin) (u : ℝ) :=
  (B.step p).U (u/4) (clock (evolve p (B.pack p)) s)

theorem motion (p : ℕ) (s : Spin) (u : ℝ) :
    B.vector p s u = clock (evolve p (B.pack p)) (s.turn (gap p*(u/4))) :=
  clock_motion (stationary (B.gram p)) s _

theorem graph (p : ℕ) (s : Spin) (u : ℝ) :
    (B.vector p s u, excitedPart p (evolve p (B.pack p)) (s.turn (gap p*(u/4)))) ∈
      (Stone.generator (B.step p)).graph := by
  rw [motion]
  exact clock_graph (stationary (B.gram p)) _

def domainState (p : ℕ) (s : Spin) (u : ℝ) : (Stone.generator (B.step p)).domain :=
  ⟨_, LinearPMap.mem_domain_of_mem_graph (B.graph p s u)⟩

def mean (p : ℕ) (s : Spin) (u : ℝ) : ℝ :=
  (⟪B.vector p s u, Stone.generator (B.step p) (B.domainState p s u)⟫_ℂ).re

theorem expectation (p : ℕ) (s : Spin) (u : ℝ) :
    B.mean p s u = gap p*s.chance := by
  have e : Stone.generator (B.step p) (B.domainState p s u) =
      excitedPart p (evolve p (B.pack p)) (s.turn (gap p*(u/4))) := by
    obtain ⟨x,hx,hy⟩ := (Stone.generator (B.step p)).mem_graph_iff.mp (B.graph p s u)
    have k : x = B.domainState p s u := Subtype.ext hx
    rw [← k]
    exact hy
  rw [mean,e,motion,clock_energy (B.gram p),Spin.same]

def rest (u : ℝ) := reading (stationary (B.gram 1)) probe.matter (u/4)
def light (u : ℝ) := reading (stationary (B.gram 2)) probe.light (u/4)

theorem rest_eq (u : ℝ) : B.rest u = fringe probe.matter.chance (probe.m*u) := by
  rw [rest,clock_reading _ (B.gram 1),probe_values.2.2.1]
  congr 1
  norm_num [gap]
  ring

theorem light_eq (u : ℝ) : B.light u = fringe probe.light.chance (probe.ν*u) := by
  rw [light,clock_reading _ (B.gram 2),probe_values.2.2.2]
  congr 1
  norm_num [gap]
  ring

def cell (τ η a : ℝ) := B.mean 1 probe.matter τ / 4 + B.mean 2 probe.light η / (4*a)

theorem cell_eq (τ η : ℝ) : B.cell τ η = probe.cell (probe.matter.turn (probe.m*τ))
    (probe.light.turn (probe.ν*η)) := by
  funext a
  rw [cell, expectation, expectation, Pair.cell, Spin.mean, Spin.mean, Spin.same, Spin.same,
    probe_values.2.2.1,probe_values.2.2.2]
  norm_num [gap, div_eq_mul_inv]
  ring

def stress (τ η a : ℝ) := diagonal (B.cell τ η a/Fluid.volume a)
  (-(deriv (B.cell τ η) a)/deriv Fluid.volume a)

theorem stress_eq (τ η a : ℝ) : B.stress τ η a = probe.stress (probe.matter.turn (probe.m*τ))
    (probe.light.turn (probe.ν*η)) a := by
  rw [stress, cell_eq]
  rfl

/-- The local response law is an input to the clock forecast. -/
def Responds (T : Lovelock.Natural) (C : History) :=
  ∀ t ∈ C.D, T.components (jet (C.H t) (C.K t)) = B.stress (C.τ t) (C.η t) (C.a t)

variable {T : Lovelock.Natural} {C : History}

theorem responds_iff : B.Responds T C ↔ ∃ f g, probe.Coupled T C f g := by
  constructor
  · intro h
    refine ⟨_, _, probe.realizes C, fun t u => ?_⟩
    rw [h t u, stress_eq]
    rfl
  rintro ⟨f,g,r⟩ t u
  rw [r.law t u, stress_eq, (r.toMotion.values u).1, (r.toMotion.values u).2]
  rfl

theorem read {f g : ℝ → Spin} (r : probe.Coupled T C f g) {t : ℝ} (u : t ∈ C.D) :
    B.rest (C.τ t) = probe.matter.transition (f t) ∧
    B.light (C.η t) = probe.light.transition (g t) := by
  rw [rest_eq, light_eq, (r.toMotion.probabilities u).1, (r.toMotion.probabilities u).2]
  exact ⟨rfl,rfl⟩

end Model

theorem agrees (τ η a : ℝ) :
    bulkModel.rest τ = boundaryModel.rest τ ∧ bulkModel.light η = boundaryModel.light η ∧
    bulkModel.stress τ η a = boundaryModel.stress τ η a := by
  rw [Model.rest_eq,Model.rest_eq,Model.light_eq,Model.light_eq,Model.stress_eq,Model.stress_eq]
  exact ⟨rfl,rfl,rfl⟩

end
end Theory.Cylinder

