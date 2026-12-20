import math.MetricOperators

/-!
# Explicit harmonics of the three- and five-spheres

Use two cyclic coordinates and a latitude on each three-sphere.
The five-sphere adds a third angle and one more latitude.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open Set

abbrev ThreePoint := Chart ℝ
abbrev FivePoint := Chart ThreePoint
abbrev Three := ℤ × ℤ × ℕ
abbrev Five := ℤ × Three × ℕ

def deg3 (a : Three) := a.1.natAbs + a.2.1.natAbs + 2*a.2.2
def deg5 (b : Five) := b.1.natAbs + deg3 b.2.1 + 2*b.2.2

def three (a : Three) : ThreePoint → ℂ :=
  product (angular 1 a.1.natAbs a.2.1.natAbs a.2.2) (turn a.1) (turn a.2.1)

def five (b : Five) : FivePoint → ℂ :=
  product (angular 2 b.1.natAbs (deg3 b.2.1) b.2.2) (turn b.1) (three b.2.1)

def lap3 := combine (sphere 1) circle
def lap5 := combine (sphere 2) lap3

theorem scales3 : Scales lap3 := circle_scales.combine _
theorem scales5 : Scales lap5 := scales3.combine _

def InThree (q : ThreePoint) := q.1 ∈ Ioo (0:ℝ) 1
def InFive (q : FivePoint) := q.1 ∈ Ioo (0:ℝ) 1 ∧ InThree q.2.2

theorem shell_eigen {X : Type*} {D : Differential X} (hD : Scales D)
    (h : ℝ) (m : ℤ) (l j : ℕ) {u : X → ℂ} (q : Chart X) (hy : q.1 ∈ Ioo (0:ℝ) 1)
    (e : D u q.2.2 = eigen (h-1) l * u q.2.2) :
    combine (sphere h) D (product (angular h m.natAbs l j) (turn m) u) q =
      eigen h (↑(m.natAbs+l+2*j : ℕ)) * product (angular h m.natAbs l j) (turn m) u q := by
  rw [separate (sphere h) hD _ q (turn_wave _ _) e,product,product,angular_reduce,
    angular_eigen _ _ _ (Nat.cast_nonneg _) _ hy]
  push_cast
  ring

theorem lap_three (a : Three) {q : ThreePoint} (e : InThree q) :
    lap3 (three a) q = eigen 1 (deg3 a) * three a q := by
  apply shell_eigen circle_scales 1 a.1 a.2.1.natAbs a.2.2 q e
  rw [circle_turn,eigen]
  push_cast
  ring

theorem lap_five (b : Five) {q : FivePoint} (e : InFive q) :
    lap5 (five b) q = eigen 2 (deg5 b) * five b q := by
  apply shell_eigen scales3 2 b.1 (deg3 b.2.1) b.2.2 q e.1
  rw [lap_three _ e.2,show (2:ℝ)-1 = 1 by norm_num]

end
end Theory.KaluzaKlein
