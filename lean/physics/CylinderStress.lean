import math.CylinderStress
import physics.EventFeedbackReadout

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

namespace Model
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : Model H)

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
