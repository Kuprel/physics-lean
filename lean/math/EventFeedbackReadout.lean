import math.EventFeedbackCoupled

/-!
# A quantum reading predicted from another without a time label

On the first half cycle of the light clock, one light return fixes the
light phase. In every coupled history the solved equations then give
proper time, the scale and the curvature at that event, and so the
return of the matter clock. A light return and a matter return at one
event also fix the coupling. The forecasts use only the preparation,
the two gaps and returns: no time label, and in the second case no
coupling either.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

/-- The phase in `[0, π]` at which population `p` returns with probability `L`. -/
def unfringe (p L : ℝ) := arccos (1-(1-L)/(2*p*(1-p)))

theorem unfringe_fringe {p z : ℝ} (h : p ∈ Ioo (0:ℝ) 1) (z₀ : 0 ≤ z) (z₁ : z ≤ π) :
    unfringe p (fringe p z) = z := by
  have c : 2*p*(1-p) ≠ 0 := (mul_pos (mul_pos two_pos h.1) (sub_pos.mpr h.2)).ne'
  rw [unfringe,fringe,sub_sub_cancel,mul_div_cancel_left₀ _ c,sub_sub_cancel]
  exact arccos_cos z₀ z₁

namespace Fluid
variable (F : Fluid)

/-- Proper time along the light clock when the initial expansion rate is `h`. -/
def time (h x : ℝ) := x + h*x^2/2 + h^2*F.A*x^3/(12*(F.A+F.B))

/-- The scale along the light clock when the initial expansion rate is `h`. -/
def scale (h x : ℝ) := 1 + h*x + h^2*F.A*x^2/(4*(F.A+F.B))

/-- The initial expansion rate recovered from a light time `x` and a proper time `τ`. -/
def rate (x τ : ℝ) := 2*(τ-x)/(x^2/2 + √(x^4/4 + F.A*x^3*(τ-x)/(3*(F.A+F.B))))

theorem rate_time {h x : ℝ} (p : 0 < h) (q : 0 < x) : F.rate x (F.time h x) = h := by
  have a := F.dust
  have b := F.radiation
  have s : x^4/4 + F.A*x^3*(F.time h x-x)/(3*(F.A+F.B)) =
      (x^2/2 + F.A*x^3*h/(6*(F.A+F.B)))^2 := by
    unfold time
    field_simp
    ring
  rw [rate,s,sqrt_sq (by positivity),div_eq_iff (by positivity)]
  unfold time
  field_simp
  ring

end Fluid

namespace World
variable (W : World)

theorem proper_time (x : ℝ) : W.proper x = W.F.time W.h x := by
  have a := W.F.dust
  have b := W.F.radiation
  rw [proper,Fluid.time,W.h_sq]
  field_simp
  ring

theorem size_scale (x : ℝ) : W.size x = W.F.scale W.h x := by
  have a := W.F.dust
  have b := W.F.radiation
  rw [size,Fluid.scale,W.h_sq]
  field_simp
  ring

theorem coupling : 3*W.h^2/(W.F.A+W.F.B) = W.κ := by
  have a := W.F.dust
  have b := W.F.radiation
  rw [W.h_sq]
  field_simp

end World

namespace Pair
variable (P : Pair)

/-- The light phase divided by the light gap, read from one light return. -/
def lightTime (L : ℝ) := unfringe P.light.chance L/P.ν

/-- The matter phase divided by the rest gap, read from one matter return. -/
def matterTime (M : ℝ) := unfringe P.matter.chance M/P.m

theorem reads {x : ℝ} (b₀ : 0 ≤ P.ν*x) (b₁ : P.ν*x ≤ π) :
    P.lightTime (fringe P.light.chance (P.ν*x)) = x := by
  rw [lightTime,unfringe_fringe P.visible b₀ b₁,mul_div_cancel_left₀ _ P.mode.ne']

theorem clocks {x : ℝ} (b₀ : 0 ≤ P.m*x) (b₁ : P.m*x ≤ π) :
    P.matterTime (fringe P.matter.chance (P.m*x)) = x := by
  rw [matterTime,unfringe_fringe P.mixing b₀ b₁,mul_div_cancel_left₀ _ P.mass.ne']

/-- The matter return forecast from one light return when the coupling is known. -/
def forecast {κ : ℝ} (k : 0 < κ) (L : ℝ) :=
  fringe P.matter.chance (P.m*(P.world k).proper (P.lightTime L))

/-- The initial expansion rate recovered from a light return and a matter
return at one event. -/
def expansion (L M : ℝ) := P.source.rate (P.lightTime L) (P.matterTime M)

/-- The coupling recovered from the same two returns. -/
def coupling (L M : ℝ) := 3*P.expansion L M^2/(P.source.A+P.source.B)

/-- The matter return at a second event forecast from three returns. -/
def predict (L M N : ℝ) :=
  fringe P.matter.chance (P.m*P.source.time (P.expansion L M) (P.lightTime N))

theorem world_time {κ : ℝ} (k : 0 < κ) (x : ℝ) :
    (P.world k).proper x = P.source.time (P.world k).h x :=
  (P.world k).proper_time x

theorem world_scale {κ : ℝ} (k : 0 < κ) (x : ℝ) :
    (P.world k).size x = P.source.scale (P.world k).h x :=
  (P.world k).size_scale x

variable {P : Pair} {T : Lovelock.Natural} {C : History} {f g : ℝ → Spin} {κ s t : ℝ}

/-- One light return on the first half cycle gives the light time, proper
time, scale and curvature in every coupled history. -/
theorem Coupled.readout (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ)
    (u : t ∈ C.D) (b₀ : 0 ≤ P.ν*C.η t) (b₁ : P.ν*C.η t ≤ π) :
    P.lightTime (P.light.transition (g t)) = C.η t ∧
    C.τ t = (P.world k).proper (P.lightTime (P.light.transition (g t))) ∧
    C.a t = (P.world k).size (P.lightTime (P.light.transition (g t))) ∧
    Lovelock.scalar (jet (C.H t) (C.K t)) =
      κ*P.m*P.matter.chance/(P.world k).size (P.lightTime (P.light.transition (g t)))^3 := by
  have e : P.lightTime (P.light.transition (g t)) = C.η t := by
    rw [(r.toMotion.probabilities u).2]
    exact P.reads b₀ b₁
  have F := r.field k v
  refine ⟨e,?_,?_,?_⟩
  · rw [e]
    exact F.1.elapsed u
  · rw [e]
    exact F.1.scale u
  rw [(r.curvature k v u).1,e,F.1.scale u]

/-- The held-out matter return equals the forecast from the light return. -/
theorem Coupled.predicts (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ)
    (u : t ∈ C.D) (b₀ : 0 ≤ P.ν*C.η t) (b₁ : P.ν*C.η t ≤ π) :
    P.matter.transition (f t) = P.forecast k (P.light.transition (g t)) := by
  rw [(r.toMotion.probabilities u).1,forecast,← (r.readout k v u b₀ b₁).2.1]

/-- Both returns at one event, each on its first half cycle, fix the
expansion rate and the coupling. -/
theorem Coupled.calibrates (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ)
    (u : s ∈ C.D) (l₀ : 0 < P.ν*C.η s) (l₁ : P.ν*C.η s ≤ π) (m₁ : P.m*C.τ s ≤ π) :
    P.matterTime (P.matter.transition (f s)) = C.τ s ∧
    P.expansion (P.light.transition (g s)) (P.matter.transition (f s)) = (P.world k).h ∧
    P.coupling (P.light.transition (g s)) (P.matter.transition (f s)) = κ := by
  have F := r.field k v
  have x : 0 < C.η s := pos_of_mul_pos_right l₀ P.mode.le
  have y : 0 < C.τ s := by
    rw [F.1.elapsed u]
    exact x.trans ((P.world k).longer x)
  have e : P.matterTime (P.matter.transition (f s)) = C.τ s := by
    rw [(r.toMotion.probabilities u).1]
    exact P.clocks (mul_pos P.mass y).le m₁
  have h : P.expansion (P.light.transition (g s)) (P.matter.transition (f s)) =
      (P.world k).h := by
    rw [expansion,(r.readout k v u l₀.le l₁).1,e,F.1.elapsed u,P.world_time k]
    exact P.source.rate_time (P.world k).h_pos x
  refine ⟨e,h,?_⟩
  rw [coupling,h]
  exact (P.world k).coupling

/-- Three returns predict the fourth, with no time label and no coupling
supplied. The scale and curvature at the second event follow too. -/
theorem Coupled.forecasts (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ)
    (us : s ∈ C.D) (l₀ : 0 < P.ν*C.η s) (l₁ : P.ν*C.η s ≤ π) (m₁ : P.m*C.τ s ≤ π)
    (u : t ∈ C.D) (b₀ : 0 ≤ P.ν*C.η t) (b₁ : P.ν*C.η t ≤ π) :
    P.matter.transition (f t) = P.predict (P.light.transition (g s))
      (P.matter.transition (f s)) (P.light.transition (g t)) ∧
    C.a t = P.source.scale (P.expansion (P.light.transition (g s)) (P.matter.transition (f s)))
      (P.lightTime (P.light.transition (g t))) ∧
    Lovelock.scalar (jet (C.H t) (C.K t)) =
      P.coupling (P.light.transition (g s)) (P.matter.transition (f s))*P.m*P.matter.chance/
        P.source.scale (P.expansion (P.light.transition (g s)) (P.matter.transition (f s)))
          (P.lightTime (P.light.transition (g t)))^3 := by
  have c := r.calibrates k v us l₀ l₁ m₁
  have d := r.readout k v u b₀ b₁
  rw [predict,c.2.1,c.2.2,← P.world_scale k,← P.world_time k]
  refine ⟨?_,d.2.2.1,d.2.2.2⟩
  rw [(r.toMotion.probabilities u).1,d.2.1]

end Pair

end
end Theory.EventGeometry.Feedback
