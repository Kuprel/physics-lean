import math.EventNearRadial

/-!
# A finite difference of two divergent light integrals

The angular advance times the impact, less the extra travel time,
extends continuously to the critical ray. In the integral that
defines the extension the radial speed occurs only in 1 + speed.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Optics intervalIntegral

variable {G : Exterior} (U : Factor G) (F : Flash G) {u : ℝ}

def actionRate (u r : ℝ) := u^2*U.kernel r/(1+speed G 1 u r)

def action (u : ℝ) := ∫ r in F.s..F.o, U.actionRate u r

theorem speed_continuous (G : Exterior) (u : ℝ) : ContinuousOn (speed G 1 u) (Ioi (√G.h)) := by
  have x : ContinuousOn (fun r : ℝ => r^2) (Ioi (√G.h)) := continuousOn_id.pow 2
  have m : ContinuousOn (fun r : ℝ => G.F (r^2)) (Ioi (√G.h)) :=
    (show ContinuousOn G.F (Ici G.h) from fun s h =>
      (G.first s h).continuousAt.continuousWithinAt).comp x (fun _ b => (inside b).le)
  exact (continuousOn_const.sub (continuousOn_const.mul
      (m.div x (fun _ b => pow_ne_zero _ (radial_pos b).ne')))).sqrt

theorem rate_cont (u : ℝ) : ContinuousOn (U.actionRate u) (Ioi (√G.h)) := by
  exact (continuousOn_const.mul U.kernel_cont).div (continuousOn_const.add (speed_continuous G u))
    (fun _ _ => (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _)).ne')

theorem continuous_action : ContinuousOn (U.action F) (Icc 0 (Optics.limit G)) := by
  let B := Icc (0:ℝ) (Optics.limit G) ×ˢ Icc F.s F.o
  have w : ContinuousOn (fun z : ℝ × ℝ => U.kernel z.2) B :=
    U.kernel_cont.comp continuousOn_snd (fun _ b => F.inner.trans_le b.2.1)
  have x : ContinuousOn (fun z : ℝ × ℝ => z.2^2) B := continuousOn_snd.pow 2
  have z : ∀ y ∈ B, √G.h < y.2 := fun _ b => F.inner.trans_le b.2.1
  have m : ContinuousOn (fun y : ℝ × ℝ => G.F (y.2^2)) B :=
    (show ContinuousOn G.F (Ici G.h) from fun s h =>
      (G.first s h).continuousAt.continuousWithinAt).comp x (fun y b => (inside (z y b)).le)
  have c : ContinuousOn (fun y : ℝ × ℝ => speed G 1 y.1 y.2) B :=
    (continuousOn_const.sub ((continuousOn_fst.pow 2).mul
      (m.div x (fun y b => pow_ne_zero _ (radial_pos (z y b)).ne')))).sqrt
  exact integrate_arc (f:=U.actionRate) F.span.le (limit_pos _).le
    (((continuousOn_fst.pow 2).mul w).div (continuousOn_const.add c)
      (fun _ _ => (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _)).ne'))

theorem action_eq (v : Valid G u) :
    U.action F u = u*U.bend F u-(U.duration F u-U.duration F 0) := by
  have b : Icc F.s F.o ⊆ Ioi (√G.h) := below_arc F.inner
  have c := (speed_continuous G u).mono b
  have p : ∀ r ∈ Icc F.s F.o, 0 < speed G 1 u r := fun _ h => v.clear.positive (b h)
  have k : ContinuousOn (fun r => U.kernel r/speed G 1 u r) (Icc F.s F.o) :=
    (U.kernel_cont.mono b).div c (fun _ h => (p _ h).ne')
  have m : ContinuousOn (fun r => U.kernel r/speed G 1 u r/(1+speed G 1 u r)) (Icc F.s F.o) :=
    k.div (continuousOn_const.add c)
    (fun _ h => (add_pos one_pos (p _ h)).ne')
  rw [U.deflection,U.excess F v,← mul_assoc,← sq,← mul_sub,action,linear,quadratic,
    ← integral_sub (k.intervalIntegrable_of_Icc F.span.le)
      (m.intervalIntegrable_of_Icc F.span.le),← integral_const_mul]
  apply integral_congr
  rw [uIcc_of_le F.span.le]
  intro r h
  have y := p r h
  rw [actionRate]
  field_simp
  ring

end
end Theory.EventGeometry.Spherical.Radial.Factor
