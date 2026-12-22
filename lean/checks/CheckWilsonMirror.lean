import math.WilsonMirror

set_option autoImplicit false

open MeasureTheory Theory.WilsonLocal Theory.WilsonTransfer Theory.WilsonMirror

section
variable {L : ℕ} [NeZero L] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

example (e : Link L) : origin e =
    (Function.update e.1 0 (if e.2 = 0 then -(e.1 0) - 1 else -(e.1 0)),e.2) := rfl
example (x : Link L → G) :
    mirror x = fun e => if e.2 = 0 then (x (origin e))⁻¹ else x (origin e) := rfl
example (H : ℕ) (e : Link L) :
    upper H e = if e.2 = 0 then (e.1 0).val < H else (e.1 0).val ≤ H := rfl
example : Continuous (mirror (G := G) (L := L)) := mirror_cont
example (x : Link L → G) : mirror (mirror x) = x := mirror_mirror x
example (β : ℝ) : MeasurePreserving mirror (law R ν L β) (law R ν L β) := mirror_law R ν β
example {H : ℕ} (hH : 0 < H) (hL : L = 2*H) (β : ℝ) (F : C(Link L → G,ℝ))
    (hF : ∀ x y : Link L → G, (∀ e, upper H e → x e = y e) → F x = F y) :
    0 ≤ ∫ x, F (mirror x) * F x ∂law R ν L β := positive R ν hH hL β F hF
end

#print axioms Theory.WilsonMirror.mirror_mirror
#print axioms Theory.WilsonMirror.mirror_law
#print axioms Theory.WilsonMirror.positive
#print axioms Theory.WilsonMirror.mirror_cont
