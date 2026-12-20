import math.CoupledReadout

/-!
# Jacobi propagation in a uniformly rotating force

Suppose the force obeys K' = K Ω - Ω K. If X solves X'' = -K X,
then X' + Ω X solves the same equation. This gives two linear
constraints on the initial force and generator using one transfer.
-/
namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open Matrix Raychaudhuri
open scoped Matrix.Norms.Operator

variable {m : ℕ} [NeZero m] (F : Tidal m) (Ω : Screen m)

def Rotating : Prop :=
  ∀ t, HasDerivAt F.K (F.K t * Ω - Ω * F.K t) t

def path (X Y : Screen m) (t : ℝ) := A F t * X + B F t * Y
def velocity (X Y : Screen m) (t : ℝ) := C F t * X + D F t * Y

theorem zero (X Y : Screen m) : path F X Y 0 = X ∧ velocity F X Y 0 = Y := by
  simp [path,velocity,A,B,C,D,JacobiEvolution.J,V,initial F.cont]

theorem solves (X Y : Screen m) (t : ℝ) :
    Deviation (path F X Y) (velocity F X Y) F.K t := by
  have a := deviation F.cont 0 (1,0) t
  have b := deviation F.cont 0 (0,1) t
  constructor
  · apply ((hasDerivAt_mul a.velocity (hasDerivAt_const t X)).add
      (hasDerivAt_mul b.velocity (hasDerivAt_const t Y))).congr_deriv
    simp [velocity,C,D]
  · apply ((hasDerivAt_mul a.law (hasDerivAt_const t X)).add
      (hasDerivAt_mul b.law (hasDerivAt_const t Y))).congr_deriv
    simp [path,A,B,Matrix.mul_assoc,mul_add,add_comm]

theorem canonical (X Y : Screen m) (t : ℝ) :
    (path F X Y t,velocity F X Y t) = evolve F.K 0 (X,Y) t := by
  simpa only [(zero F X Y).1,(zero F X Y).2] using
    JacobiEvolution.unique F.cont 0 t (solves F X Y)

variable {F Ω}

omit [NeZero m] in
theorem Rotating.solution (h : Rotating F Ω) {X Y : ℝ → Screen m}
    (p : ∀ t, Deviation X Y F.K t) (t : ℝ) :
    Deviation (fun s => Ω * X s + Y s)
      (fun s => Ω * Y s - F.K s * X s) F.K t := by
  constructor
  · apply ((hasDerivAt_mul (hasDerivAt_const t Ω) (p t).velocity).add (p t).law).congr_deriv
    simp [sub_eq_add_neg]
  · apply ((hasDerivAt_mul (hasDerivAt_const t Ω) (p t).law).sub
      (hasDerivAt_mul (h t) (p t).velocity)).congr_deriv
    noncomm_ring

theorem Rotating.identity (h : Rotating F Ω) (X Y : Screen m) (t : ℝ) :
    Ω * path F X Y t + velocity F X Y t =
      path F (Ω*X+Y) (Ω*Y-F.K 0*X) t := by
  have e := JacobiEvolution.unique F.cont 0 t (h.solution (solves F X Y))
  rw [(zero F X Y).1,(zero F X Y).2,← canonical] at e
  exact congrArg Prod.fst e

theorem Rotating.constraints (h : Rotating F Ω) (t : ℝ) :
    D F t - A F t = B F t*Ω - Ω*B F t ∧
    C F t = A F t*Ω - Ω*A F t - B F t*F.K 0 := by
  have a := h.identity 1 0 t
  have b := h.identity 0 1 t
  simp only [path,velocity,mul_one,mul_zero,zero_add,add_zero,sub_zero,zero_sub,mul_neg] at a b
  constructor
  · rw [← add_sub_cancel_left (Ω * B F t) (D F t),b]
    noncomm_ring
  · rw [← add_sub_cancel_left (Ω * A F t) (C F t),a]
    noncomm_ring

end
end Theory.JacobiEvolution.Coupled.Full
