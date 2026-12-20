import math.EventFeedbackMotion
import math.EventFeedbackGauge

/-!
# A coupled history defined by instantaneous quantum states

Calculate both source components from the Hamiltonian expectation
and its volume derivative at the current spins. Impose a local
metric law only after forming this quantum stress. Neither the
future populations nor the expansion function are inputs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

namespace Pair
variable (P : Pair)

def cell (s r : Spin) (a : ℝ) := s.energy P.m + r.energy (P.ν/a)
def rho (s r : Spin) (a : ℝ) := P.cell s r a/Fluid.volume a
def pressure (s r : Spin) (a : ℝ) := -(deriv (P.cell s r) a)/deriv Fluid.volume a
def stress (s r : Spin) (a : ℝ) := diagonal (P.rho s r a) (P.pressure s r a)
def world {κ : ℝ} (k : 0 < κ) : World := ⟨P.source,κ,k⟩

structure Coupled (P : Pair) (T : Lovelock.Natural) (C : History) (f g : ℝ → Spin)
    : Prop extends Motion P C f g where
  law : ∀ t ∈ C.D, T.components (jet (C.H t) (C.K t)) = P.stress (f t) (g t) (C.a t)

variable {P : Pair} {T : Lovelock.Natural} {C : History} {f g : ℝ → Spin}
  {κ : ℝ} {t : ℝ}

theorem Motion.source (r : P.Motion C f g) (u : t ∈ C.D) :
    P.cell (f t) (g t) = P.source.energy := by
  funext a
  rw [cell,(r.values u).1,(r.values u).2,P.energy]

theorem Motion.components (r : P.Motion C f g) (u : t ∈ C.D) :
    P.rho (f t) (g t) (C.a t) = P.source.density (C.a t) ∧
    P.pressure (f t) (g t) (C.a t) = P.source.pressure (C.a t) := by
  have p := C.space t u
  have d : HasDerivAt Fluid.volume (3*C.a t^2) (C.a t) := by
    simpa using! (hasDerivAt_id' (C.a t)).pow 3
  rw [rho,pressure,r.source u,← P.source.cell p,mul_div_cancel_right₀ _
    (by unfold Fluid.volume; positivity),(P.source.work p).deriv,d.deriv,neg_mul,neg_neg,
    mul_div_cancel_right₀ _ (by positivity)]
  exact ⟨rfl,rfl⟩

theorem iff_field (k : 0 < κ) (v : Calibrated T κ) :
    P.Coupled T C f g ↔ P.Motion C f g ∧ C.Field (P.world k) := by
  rw [← C.response_iff (W:=P.world k) v]
  constructor
  · intro r
    refine ⟨r.toMotion,fun i u => ?_⟩
    have s := r.law i u
    rw [stress,(r.toMotion.components u).1,(r.toMotion.components u).2] at s
    exact s
  rintro ⟨r,h⟩
  refine ⟨r,fun i u => ?_⟩
  rw [stress,(r.components u).1,(r.components u).2]
  exact h i u

theorem Coupled.field (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ) :
    C.Field (P.world k) := ((iff_field k v).mp r).2

theorem Coupled.curvature (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ)
    (u : t ∈ C.D) :
    Lovelock.scalar (jet (C.H t) (C.K t)) = κ*P.m*P.matter.chance/C.a t^3 ∧
    0 < Lovelock.scalar (jet (C.H t) (C.K t)) := by
  have p := C.space t u
  have e := P.mixing.1
  have m := P.mass
  rw [(r.field k v).scalar u]
  change κ*(P.m*P.matter.chance)/C.a t^3 = _ ∧ 0 < κ*(P.m*P.matter.chance)/C.a t^3
  rw [mul_assoc]
  exact ⟨rfl,by positivity⟩

theorem Coupled.launch (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ) :
    3*C.H 0^2 = κ*(P.m*P.matter.chance+P.ν*P.light.chance) ∧
    Lovelock.scalar (jet (C.H 0) (C.K 0)) = κ*P.m*P.matter.chance := by
  have h := (r.field k v).1 0 C.launch
  have s := (r.curvature k v C.launch).1
  change 3*C.H 0^2 = κ*P.source.density (C.a 0) at h
  rw [C.size0,P.at_launch.1] at h
  rw [C.size0,one_pow,div_one] at s
  exact ⟨h,s⟩

theorem Coupled.focus (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ)
    (u : t ∈ C.D) :
    -2*C.K t = κ*(P.rho (f t) (g t) (C.a t)+P.pressure (f t) (g t) (C.a t)) := by
  have a := r.field k v
  rw [(r.toMotion.components u).1,(r.toMotion.components u).2]
  change -2*C.K t = (P.world k).κ*((P.world k).F.density _+(P.world k).F.pressure _)
  linarith only [a.1 t u,a.2 t u]

theorem realization (P : Pair) (k : 0 < κ) (v : Calibrated T κ) (U : Gauge) :
    ∃ f g, P.Coupled T (U.curve (P.world k)) f g :=
  ⟨_,_,(iff_field k v).mpr ⟨P.realizes _,U.field _⟩⟩

end Pair

end
end Theory.EventGeometry.Feedback
