import math.EventFeedbackHistory
import math.EventFeedbackGravity

/-!
# The full metric response without choosing the time label

Every allowed tensor law gives the same solution as a function of
the light clock. Every positive change of speed along that clock
realizes a history with the same relation between the readings.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

namespace History
variable (C : History)

def Responds (T : Lovelock.Natural) (F : Fluid) :=
  ∀ t ∈ C.D, T.components (jet (C.H t) (C.K t)) =
    diagonal (F.density (C.a t)) (F.pressure (C.a t))

theorem response_iff {T : Lovelock.Natural} {W : World} (p : Calibrated T W.κ) :
    C.Responds T W.F ↔ C.Field W := by
  constructor
  · intro v
    exact ⟨fun t u => ((p.law _ _ _ _).mp (v t u)).1,
      fun t u => ((p.law _ _ _ _).mp (v t u)).2⟩
  intro v t u
  exact (p.law _ _ _ _).mpr ⟨v.1 t u,v.2 t u⟩

theorem conserved (F : Fluid) {t : ℝ} (u : t ∈ C.D) :
    HasDerivAt (fun s => F.density (C.a s))
      (-3*C.N t*C.H t*(F.density (C.a t)+F.pressure (C.a t))) t :=
  F.conservation (C.space t u) (C.da t u)

variable {C : History} {W : World} {t : ℝ}

theorem Constraint.H (v : C.Constraint W) (u : t ∈ C.D) : C.H t = W.H (C.η t) := by
  rw [World.H,← v.scale u,eq_div_iff (pow_ne_zero _ (C.space _ u).ne'),mul_comm,v.speed u]

theorem Field.K (v : C.Field W) (u : t ∈ C.D) : C.K t = W.K (C.η t) := by
  have l := v.1 t u
  have r := v.2 t u
  have s := W.F.trace (C.space t u)
  rw [World.K,← v.1.scale u,← v.1.H u]
  linear_combination (l + 3*r + W.κ*s) / 6

theorem Field.scalar (v : C.Field W) (u : t ∈ C.D) :
    Lovelock.scalar (jet (C.H t) (C.K t)) = W.κ*W.F.A/C.a t^3 := by
  rw [v.1.H u,v.K u,v.1.scale u,W.curvature]

theorem Field.unique {B : History} (v : C.Field W) (w : B.Field W)
    {s : ℝ} (u : t ∈ C.D) (b : s ∈ B.D) (e : C.η t = B.η s) :
    C.τ t = B.τ s ∧ C.a t = B.a s ∧ C.H t = B.H s ∧ C.K t = B.K s := by
  rw [v.1.elapsed u,w.1.elapsed b,v.1.scale u,w.1.scale b,v.1.H u,w.1.H b,v.K u,w.K b,e]
  exact ⟨rfl,rfl,rfl,rfl⟩

end History

structure Gauge where
  x : ℝ → ℝ
  z : x 0 = 0
  rate : ∀ t ≥ 0, 0 < deriv x t
  smooth : ∀ t ≥ 0, DifferentiableAt ℝ x t

namespace Gauge
variable (U : Gauge) (W : World)

theorem d {t : ℝ} (u : 0 ≤ t) : HasDerivAt U.x (deriv U.x t) t :=
  (U.smooth t u).hasDerivAt

theorem increasing : StrictMonoOn U.x (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun _ u => (U.d u).continuousAt.continuousWithinAt)
    (fun t u => U.rate _ (interior_subset u : t ∈ Ici 0))

theorem nonneg {t : ℝ} (u : 0 ≤ t) : 0 ≤ U.x t :=
  U.z.ge.trans (U.increasing.monotoneOn self_mem_Ici u u)

def curve : History where
  D := Ici 0
  interval := convex_Ici _
  launch := self_mem_Ici
  N t := W.size (U.x t)*deriv U.x t
  a := W.size ∘ U.x
  H := W.H ∘ U.x
  K := W.K ∘ U.x
  η := U.x
  τ := W.proper ∘ U.x
  lapse t u := mul_pos (W.large (U.nonneg u)) (U.rate _ u)
  space t u := W.large (U.nonneg u)
  expanding t u := W.positive (U.nonneg u)
  da t u := by
    apply ((W.dsize (U.x t)).comp t (U.d u)).congr_deriv
    rw [← W.time_rate (U.nonneg u)]
    simp only [Function.comp_apply]
    ring
  dH t u := by
    apply ((W.derivative (U.nonneg u)).comp t (U.d u)).congr_deriv
    simp only [Function.comp_apply]
    ring
  light t u := by
    rw [Function.comp_apply,mul_comm,mul_div_cancel_right₀ _ (W.large (U.nonneg u)).ne']
    exact U.d u
  proper t u := (W.dproper _).comp _ (U.d u)
  size0 := by rw [Function.comp_apply,U.z,W.origin.1]
  light0 := U.z
  proper0 := by rw [Function.comp_apply,U.z,W.origin.2.1]

theorem field : (U.curve W).Field W :=
  ⟨fun t u => W.temporal (U.nonneg (t:=t) u),fun t u => W.spatial (U.nonneg (t:=t) u)⟩

def standard : Gauge where
  x t := t
  z := rfl
  rate t _ := by rw [(hasDerivAt_id' t).deriv]; exact one_pos
  smooth t _ := (hasDerivAt_id' t).differentiableAt

theorem realized (W : World) :
    ∃ C : History, C.Field W ∧ C.D = Ici 0 ∧ ∀ t, C.η t = t :=
  ⟨standard.curve W,standard.field W,rfl,fun _ => rfl⟩

end Gauge

end
end Theory.EventGeometry.Feedback
