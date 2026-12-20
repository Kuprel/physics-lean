import math.EventExchangeCount

/-!
# A finite-gap test with three masses

Three independent unitary experiments have to give consistent
dimension ratios. Using a strictly thermal exponent at the upper
mass violates this test. Among quadratic corrections with a common
coefficient, only the midpoint value restores consistency.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

variable {a b c : ℕ}

def Scatter.score (U : Scatter a b) := log (U.absorb/U.emit)

theorem cycle (U : Scatter a b) (V : Scatter b c) (W : Scatter a c)
    (x : 0 < a) (y : 0 < b) (z : 0 < c)
    (u : 0 < U.emit) (v : 0 < V.emit) (w : 0 < W.emit) :
    W.score = V.score + U.score := by
  rw [Scatter.score,Scatter.score,Scatter.score,U.sizes x y u,V.sizes y z v,W.sizes x z w]
  ring

def stationary (G M ω : ℝ) := 8*π*G*M*ω
def trial (G k M ω : ℝ) := stationary G M ω-k*ω^2

theorem obstruction (G M x y k : ℝ) :
    trial G k M (x+y) - (trial G k M x + trial G k (M-x) y) = 2*(4*π*G-k)*x*y := by
  unfold trial stationary
  ring

theorem fails {G M x y : ℝ} (g : 0 < G) (u : 0 < x) (v : 0 < y) :
    stationary G M x + stationary G (M-x) y < stationary G M (x+y) := by
  rw [← sub_pos]
  have h : 0 < 8*π*G*x*y := by positivity
  unfold stationary
  linarith only [h]

theorem correction {G M x y k : ℝ} (u : 0 < x) (v : 0 < y) :
    trial G k M (x+y) = trial G k M x + trial G k (M-x) y ↔ k = 4*π*G := by
  rw [← sub_eq_zero,obstruction]
  simp [u.ne',v.ne',sub_eq_zero]
  exact eq_comm

theorem necessary {G M x y k : ℝ} (u : 0 < x) (v : 0 < y)
    (A : Scatter a b) (B : Scatter b c) (C : Scatter a c)
    (p : 0 < a) (q : 0 < b) (r : 0 < c)
    (i : 0 < A.emit) (j : 0 < B.emit) (l : 0 < C.emit)
    (e : A.score = trial G k (M-x) y) (f : B.score = trial G k M x)
    (t : C.score = trial G k M (x+y)) : k = 4*π*G :=
  (correction u v).mp (by rw [← e,← f,← t,cycle A B C p q r i j l])

def surface (G M : ℝ) := 4*π*(2*G*M)^2

theorem midpoint {G : ℝ} (g : 0 < G) (M ω : ℝ) :
    trial G (4*π*G) M ω = stationary G (M-ω/2) ω ∧
    trial G (4*π*G) M ω = (surface G M - surface G (M-ω))/(4*G) := by
  unfold trial stationary surface
  exact ⟨by ring,by field_simp; ring⟩

end
end Theory.EventGeometry.Entropy
