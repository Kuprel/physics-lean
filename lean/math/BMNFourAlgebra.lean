import math.BMNFourMoments

/-!
# Exact polynomial division of the wave residual
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

def lead (t p : ℝ) := 5*p^4/64 + 3*t*p^5/128 + t^2*p^6/512

def foldTrace (t p : ℝ) := (3/2-bulkRate t p/8)*offset t p-4

def narrow (t p k : ℝ) :=
  edgeSize p k * (p^2*(bulkRate t p-4)/64 + 5*offset t p/2 -
    3*foldTrace t p/2 + bulkRate t p^2/8)

def wide (t p k : ℝ) := edgeSize p k * (foldTrace t p + bulkRate t p)/8

theorem lead_eq (t p : ℝ) :
    let a := bulkRate t p
    a - p - t*a^2/4 + t^2*a^3/8 = t^3*lead t p := by
  dsimp only [bulkRate,lead]
  ring

theorem narrow_eq (t p k : ℝ) :
    let h := edgeSize p k
    let a := bulkRate t p
    let T := trace t p k
    t*h - t*(a*t*h+T)/4 + t^2*(5*T/2-3*outerTrace a t h T/2+t*h*a^2/8) -
      t^2*p*nextSize t p k = t^3*narrow t p k := by
  dsimp only [trace,narrow,foldTrace,nextSize,outerTrace,offset,bulkRate]
  ring

theorem wide_eq (t p k : ℝ) :
    let h := edgeSize p k
    let a := bulkRate t p
    let T := trace t p k
    (-t^2*h/4) + t^2*((outerTrace a t h T+t*h*a)/8) + t^2*nextSize t p k =
      t^3*wide t p k := by
  dsimp only [trace,wide,foldTrace,nextSize,outerTrace]
  ring

theorem collect_terms {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u v w r : V) (t p k : ℝ) :
    let h := edgeSize p k
    let a := bulkRate t p
    let T := trace t p k
    a • u + (t*h) • v +
      t • ((-a^2/4) • u + (-(a*t*h+T)/4) • v + (-t*h/4) • w) +
      t^2 • ((a^3/8) • u +
        (5*T/2-3*outerTrace a t h T/2+t*h*a^2/8) • v +
        ((outerTrace a t h T+t*h*a)/8) • w + (t*h/8) • r) +
      (t^2*nextSize t p k) • w - p • (u + (t^2*nextSize t p k) • v) =
      t^3 • (lead t p • u + narrow t p k • v + wide t p k • w + (h/8) • r) := by
  dsimp only
  rw [smul_add (t^3),smul_add (t^3),smul_add (t^3),smul_smul (t^3) (lead _ _),
    smul_smul (t^3) (narrow _ _ _),smul_smul (t^3) (wide _ _ _),
    ← lead_eq,← narrow_eq,← wide_eq]
  module

end
end Theory.PlaneWave.FourLoop
