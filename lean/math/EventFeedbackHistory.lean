import math.EventFeedbackScale

/-!
# An arbitrary time label for a history

The lapse is any positive conversion from label increments to
proper time. A second clock accumulates conformal time. The
constraint is the temporal source equation, with no pressure
equation in this file.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

theorem same_rate {I : Set ℝ} (u : Convex ℝ I) (z : (0:ℝ) ∈ I)
    {f g r : ℝ → ℝ} (e : f 0 = g 0)
    (d : ∀ t ∈ I, HasDerivAt f (r t) t)
    (h : ∀ t ∈ I, HasDerivAt g (r t) t) : EqOn f g I := by
  have k (t) (v : t ∈ I) : HasDerivAt (fun s => f s-g s) 0 t := by
    simpa only [sub_self] using! (d t v).sub (h t v)
  intro t v
  have j := u.norm_image_sub_le_of_norm_deriv_le
    (fun s a => (k s a).differentiableAt)
    (fun s a => le_of_eq ((congrArg norm (k s a).deriv).trans norm_zero)) z v
  simpa [e,sub_eq_zero] using j

structure History where
  D : Set ℝ
  interval : Convex ℝ D
  launch : 0 ∈ D
  N : ℝ → ℝ
  a : ℝ → ℝ
  H : ℝ → ℝ
  K : ℝ → ℝ
  η : ℝ → ℝ
  τ : ℝ → ℝ
  lapse : ∀ t ∈ D, 0 < N t
  space : ∀ t ∈ D, 0 < a t
  expanding : ∀ t ∈ D, 0 < H t
  da : ∀ t ∈ D, HasDerivAt a (N t*a t*H t) t
  dH : ∀ t ∈ D, HasDerivAt H (N t*K t) t
  light : ∀ t ∈ D, HasDerivAt η (N t/a t) t
  proper : ∀ t ∈ D, HasDerivAt τ (N t) t
  size0 : a 0 = 1
  light0 : η 0 = 0
  proper0 : τ 0 = 0

namespace History
variable (C : History)

def Constraint (W : World) := ∀ t ∈ C.D, 3*C.H t^2 = W.κ*W.F.density (C.a t)
def Field (W : World) := C.Constraint W ∧
  ∀ t ∈ C.D, 2*C.K t + 3*C.H t^2 = -(W.κ*W.F.pressure (C.a t))

theorem light_increases : StrictMonoOn C.η C.D := by
  apply strictMonoOn_of_deriv_pos C.interval
    (fun t p => (C.light t p).continuousAt.continuousWithinAt)
  intro t p
  have u := interior_subset p
  rw [(C.light t u).deriv]
  exact div_pos (C.lapse t u) (C.space t u)

theorem time_increases : StrictMonoOn C.τ C.D := by
  apply strictMonoOn_of_deriv_pos C.interval
    (fun t p => (C.proper t p).continuousAt.continuousWithinAt)
  intro t p
  have u := interior_subset p
  rw [(C.proper t u).deriv]
  exact C.lapse t u

theorem order {s t : ℝ} (p : s ∈ C.D) (q : t ∈ C.D) :
    C.η s ≤ C.η t ↔ C.τ s ≤ C.τ t := by
  rw [C.light_increases.le_iff_le p q,C.time_increases.le_iff_le p q]

def momentum (W : World) (t : ℝ) := √(W.κ*(W.F.A*C.a t + W.F.B)/3)

variable {C : History} {W : World} (v : C.Constraint W)
include v

theorem Constraint.squared {t : ℝ} (u : t ∈ C.D) :
    W.κ*(W.F.A*C.a t + W.F.B)/3 = (C.a t^2*C.H t)^2 := by
  have p := C.space t u
  have k := v t u
  rw [Fluid.density] at k
  field_simp at k
  linear_combination -k / 3

theorem Constraint.velocity {t : ℝ} (u : t ∈ C.D) :
    C.momentum W t = C.a t^2 * C.H t := by
  have a := C.space t u
  have p := C.expanding t u
  rw [momentum,v.squared u,sqrt_sq (by positivity)]

theorem Constraint.linear {t : ℝ} (u : t ∈ C.D) :
    HasDerivAt (C.momentum W) (W.κ*W.F.A/6 * (C.N t/C.a t)) t := by
  have a := C.space t u
  have p := C.expanding t u
  have d := ((((C.da t u).const_mul W.F.A).add_const W.F.B).const_mul W.κ).div_const 3
  apply (d.sqrt (by rw [v.squared u]; positivity)).congr_deriv
  rw [v.squared u,sqrt_sq (by positivity)]
  field_simp
  ring

theorem Constraint.speed {t : ℝ} (u : t ∈ C.D) :
    C.a t^2 * C.H t = W.v (C.η t) := by
  have a : EqOn (C.momentum W) (W.v ∘ C.η) C.D := by
    apply same_rate C.interval C.launch (r := fun t => W.κ*W.F.A/6 * (C.N t/C.a t))
    · simp [momentum,C.size0,C.light0,World.v,World.h]
    · exact fun _ z => v.linear z
    intro i z
    exact (W.dv (C.η i)).comp i (C.light i z)
  exact (v.velocity u).symm.trans (a u)

theorem Constraint.scale {t : ℝ} (u : t ∈ C.D) : C.a t = W.size (C.η t) := by
  have k : EqOn C.a (W.size ∘ C.η) C.D := by
    apply same_rate C.interval C.launch (r := fun i => C.N i*C.a i*C.H i)
      (by simp [C.size0,C.light0,W.origin.1]) C.da
    intro i z
    apply ((W.dsize (C.η i)).comp i (C.light i z)).congr_deriv
    rw [← v.speed z]
    have p := C.space i z
    field_simp
  exact k u

theorem Constraint.elapsed {t : ℝ} (u : t ∈ C.D) : C.τ t = W.proper (C.η t) := by
  have k : EqOn C.τ (W.proper ∘ C.η) C.D := by
    apply same_rate C.interval C.launch (r := C.N)
      (by simp [C.proper0,C.light0,W.origin.2.1]) C.proper
    intro i z
    apply ((W.dproper (C.η i)).comp i (C.light i z)).congr_deriv
    rw [← v.scale z,mul_div_cancel₀ _ (C.space i z).ne']
  exact k u

end History

end
end Theory.EventGeometry.Feedback
