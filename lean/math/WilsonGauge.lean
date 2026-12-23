import math.WilsonHalfSpace
import math.WilsonPairTorus

/-!
# Gauge invariant observables on ℤ^d

A change of gauge multiplies the link from v to w by h(v) on the left and by h(w)⁻¹ on the
right. Plaquette traces do not see it. Neither do the two dressed squares of
`math.WilsonPairTorus`.

The Hilbert space of `math.WilsonHalfSpace` is built from all local observables, gauge
invariant or not. With the results here the upper bound on the lattice mass needs only the
gauge invariant ones.
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonPair
noncomputable section

section
variable [Extra]
variable {G : Type} [Group G]

/-- A change of gauge. The group element h v acts at the site v. -/
def regauge (h : (Axis → ℤ) → G) : (Cell → G) → Cell → G :=
  gauge (fun e : Cell => e.1) (fun e => e.1 + unit e.2) h

theorem regauge_apply (h : (Axis → ℤ) → G) (x : Cell → G) (e : Cell) :
    regauge h x e = h e.1 * x e * (h (e.1 + unit e.2))⁻¹ := rfl

theorem face_regauge (p : (Axis → ℤ) × Plane) (h : (Axis → ℤ) → G) (x : Cell → G) :
    (grid unit).face p (regauge h x) = h p.1 * (grid unit).face p x * (h p.1)⁻¹ := by
  simp only [Sides.face,grid,regauge_apply]
  rw [add_right_comm p.1 (unit p.2.val.2) (unit p.2.val.1)]
  group

theorem shift_regauge (a : Axis → ℤ) (h : (Axis → ℤ) → G) (x : Cell → G) :
    shift a (regauge h x) = regauge (fun v => h (v + a)) (shift a x) := by
  funext e
  simp only [shift,regauge_apply]
  rw [add_right_comm]

variable [TopologicalSpace G]

/-- An observable which does not depend on the gauge. -/
def GaugeInvariant {A : Type} [TopologicalSpace A] (F : C(Cell → G,A)) : Prop :=
  ∀ h x, F (regauge h x) = F x

end

/-! ## The dressed squares -/

section
variable {G : Type} [Group G]

theorem bottom_face (x : Cell → G) : square (fun i => x (bottom i)) =
    (grid unit).face (0,⟨(1,2),by decide⟩) x := by
  have a : bottom 0 = ((0 : Axis → ℤ),(1 : Axis)) := by decide +kernel
  have b : bottom 1 = ((0 : Axis → ℤ) + unit 1,(2 : Axis)) := by decide +kernel
  have c : bottom 2 = ((0 : Axis → ℤ) + unit 2,(1 : Axis)) := by decide +kernel
  have d : bottom 3 = ((0 : Axis → ℤ),(2 : Axis)) := by decide +kernel
  simp only [square,a,b,c,d,Sides.face,grid,mul_assoc]

theorem top_face (x : Cell → G) : square (fun i => x (top i)) =
    (grid unit).face (unit 0,⟨(1,2),by decide⟩) x := by
  have a : top 0 = (unit 0,(1 : Axis)) := by decide +kernel
  have b : top 1 = (unit 0 + unit 1,(2 : Axis)) := by decide +kernel
  have c : top 2 = (unit 0 + unit 2,(1 : Axis)) := by decide +kernel
  have d : top 3 = (unit 0,(2 : Axis)) := by decide +kernel
  simp only [square,a,b,c,d,Sides.face,grid,mul_assoc]

variable {N : Type} [TopologicalSpace G] [IsTopologicalGroup G] [Fintype N] [DecidableEq N]
  (R : Colour G N) (β : ℝ)

omit [IsTopologicalGroup G] in
theorem cost_regauge [Extra] (p : (Axis → ℤ) × Plane) (h : (Axis → ℤ) → G) (x : Cell → G) :
    cost R β p (regauge h x) = cost R β p x := by
  rw [cost,cost,face_regauge,R.invariant]

theorem lower_regauge (f : C(G,ℝ)) (hf : ∀ u a, f (u * a * u⁻¹) = f a) :
    GaugeInvariant (lower R β f) := by
  intro h x
  change Real.exp (∑ p ∈ below, cost R β p (regauge h x)) *
    f (square fun i => regauge h x (bottom i)) =
      Real.exp (∑ p ∈ below, cost R β p x) * f (square fun i => x (bottom i))
  simp only [cost_regauge]
  rw [bottom_face (regauge h x),face_regauge,hf,← bottom_face]

theorem upper_regauge (f : C(G,ℝ)) (hf : ∀ u a, f (u * a * u⁻¹) = f a) :
    GaugeInvariant (upper R β f) := by
  intro h x
  change Real.exp (∑ p ∈ above, cost R β p (regauge h x)) *
    f (square fun i => regauge h x (top i)) =
      Real.exp (∑ p ∈ above, cost R β p x) * f (square fun i => x (top i))
  simp only [cost_regauge]
  rw [top_face (regauge h x),face_regauge,hf,← top_face]

end
end
end Theory.WilsonVacuum
