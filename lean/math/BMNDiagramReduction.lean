import math.BMNDiagramPowers

/-!
# The two-loop propagator reduction to bubbles and one finite integral
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

/- The lines i,j,m,b,a carry k, k-p, l, l-p, k-l with p²=1.
We use i=j=m=1, b=1+r e, a=e and dimension 4-2e. The input is a
finite integration-by-parts prescription for dimensionally regulated
graphs. This file solves its equations in both directions. -/

/-- Boundary terms from contracting one propagator. Each is a product
of bubbles, divided by the square of the unit bubble. -/
structure Edges where
  A₀ : ℝ
  B₀ : ℝ
  L₀ : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  D : ℝ
  E : ℝ
  H : ℝ
  W₀ : ℝ
  U₀ : ℝ
  u' : ℝ
  w' : ℝ

def edges (r e : ℝ) : Edges where
  A₀ := moved 0 1 e * bubble 2 r e
  B₀ := moved 0 1 e * bubble 0 (r+2) e
  L₀ := moved r 1 e * bubble 0 (r+2) e
  u := bubble 0 1 e * bubble 0 (r+2) e
  v := bubble 0 1 e * bubble 2 r e
  w := bubble 1 r e * bubble 0 (r+2) e
  D := bubble 1 r e * raised 0 (r+2) e
  E := bubble 0 1 e * raised 0 (r+2) e
  H := bubble 0 1 e * raised r 2 e
  W₀ := raised 0 1 e * bubble 0 (r+2) e
  U₀ := bubble 0 1 e * moved 0 (r+2) e
  u' := raised 1 0 e * bubble 0 (r+2) e
  w' := moved 1 r e * bubble 0 (r+2) e

/-- A,B,C,L raise i,j,m,b respectively. L includes its multiplier b.
V raises a and lowers b. U raises m and lowers b. W raises j in V. -/
structure Shifts where
  A : ℝ
  B : ℝ
  C : ℝ
  L : ℝ
  V : ℝ
  U : ℝ
  W : ℝ

/-- G is the two-loop graph and Z has the central index a increased
by one. The first four identities use the external vertices as origins.
The last four include the triangle rule on Z and V. -/
structure Rules (t : Edges) (d a b G Z : ℝ) (x : Shifts) : Prop where
  kp : x.A = -(d-3-a)*G + t.A₀ + a*t.v - a*x.V
  k : x.B = -(d-3-a)*G + t.B₀ + a*t.u - a*t.w
  lp : x.C = -(d-1-2*b-a)*G + x.U + a*x.V - a*t.v
  l : x.L = -(d-2-b-a)*G + b*t.L₀ + a*t.w - a*t.u
  kz : x.A+x.B = (d-4-2*a)*Z + t.D + x.W
  lz : x.C+x.L = (d-3-b-2*a)*Z + t.E + b*t.H
  kv : x.W = -(d-4-a)*x.V + t.W₀ + (a+1)*(t.u'-t.w')
  lv : x.U+(b-1)*G = (d-2-b-2*a)*x.V + t.U₀ + (b-1)*t.v

def firstEdge (t : Edges) (a : ℝ) :=
  t.A₀+t.B₀+a*(t.v+t.u-t.w)-t.D-t.W₀-(a+1)*(t.u'-t.w')

def secondEdge (t : Edges) (a b : ℝ) :=
  t.U₀+(b-1-a)*t.v+b*t.L₀+a*(t.w-t.u)-t.E-b*t.H

theorem eliminate {t : Edges} {d a b G Z : ℝ} {x : Shifts} (h : Rules t d a b G Z x) :
    2*(d-3-a)*G = (4+2*a-d)*(Z-x.V)+firstEdge t a ∧
    2*(d-2-b-a)*G = (3+b+2*a-d)*Z+(d-2-b-a)*x.V+secondEdge t a b := by
  unfold firstEdge secondEdge
  constructor
  · linear_combination h.kp + h.k - h.kz - h.kv
  · linear_combination h.lp + h.l - h.lz + h.lv

def reconstruct (t : Edges) (d a b G V : ℝ) : Shifts :=
  let U := (d-2-b-2*a)*V+t.U₀+(b-1)*t.v-(b-1)*G
  { A := -(d-3-a)*G + t.A₀ + a*t.v - a*V
    B := -(d-3-a)*G + t.B₀ + a*t.u - a*t.w
    C := -(d-1-2*b-a)*G + U + a*V - a*t.v
    L := -(d-2-b-a)*G + b*t.L₀ + a*t.w - a*t.u
    V := V
    U := U
    W := -(d-4-a)*V + t.W₀ + (a+1)*(t.u'-t.w') }

theorem restore {t : Edges} {d a b G Z V : ℝ}
    (k : 2*(d-3-a)*G=(4+2*a-d)*(Z-V)+firstEdge t a)
    (l : 2*(d-2-b-a)*G=(3+b+2*a-d)*Z+(d-2-b-a)*V+secondEdge t a b) :
    Rules t d a b G Z (reconstruct t d a b G V) := by
  unfold firstEdge at k
  unfold secondEdge at l
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,rfl,?_⟩ <;> dsimp only [reconstruct]
  · linear_combination -k
  · linear_combination -l
  · ring

end
end Theory.PlaneWave.Diagram
