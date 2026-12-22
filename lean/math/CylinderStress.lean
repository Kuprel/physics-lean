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

end Model

end
end Theory.Cylinder
