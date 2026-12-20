import math.EventOrbitCoverage
import math.EventSphericalSky
import math.EventSphericalClock

/-!
# From untimed records at unlabelled orbits to light

A dense set of probes determines all the squared radii, the profile
on and outside the photon sphere, the peak, and a shadow prediction.
All clocks may have different elapsed times and orientations.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Set Real Orbital JacobiEvolution.Coupled

variable {E : Type*}

def angular (p : Snapshot) (x b : ℝ) := intercept p / (x*(b-slope p))

def prediction (P : E → Snapshot) (i : E) := angular (P i) (radiusSq P i) (peak P)

namespace Fits
variable {G : Exterior} {P : E → Snapshot} (f : Fits P G)

def sees (i : E) := G.Pass (f.x i) (G.site (f.x i) (f.outer i)).rider
def signal (i : E) := angular (P i) (f.x i) (G.A G.p)

theorem observed (i : E) : Cap (f.sees i) (f.signal i) := by
  rw [signal,angular,f.intercept_eq,f.slope_eq]
  exact G.moving (f.outer i)

include f in
theorem above (i : E) : slope (P i) < G.A G.p := by
  rw [f.slope_eq]
  exact G.anti G.hp.le (f.inside _) (f.outer _)

theorem positive (i : E) : 0 < f.signal i := by
  have a := G.p_pos.trans (f.outer i)
  have b := sub_pos.mpr (f.above i)
  rw [signal,angular,f.intercept_eq]
  exact div_pos (G.intercept_pos (f.outer i)) (mul_pos a b)

theorem clock (i : E) {t : ℝ} (e : Seen (P i) (G.site (f.x i) (f.outer i)) t) :
    Solver.elapsed (P i) = t := e.elapsed_eq (f.good i)

theorem reconstruction (d : f.Dense) :
    photonSq P = G.p ∧ peak P = G.A G.p ∧ EqOn (envelope P) G.F (Ici G.p) ∧
    ∀ i, radiusSq P i = f.x i ∧ Cap (f.sees i) (prediction P i) ∧
      ∀ t, Seen (P i) (G.site (f.x i) (f.outer i)) t → Solver.elapsed (P i) = t := by
  refine ⟨f.photon d,f.barrier d,fun _ h => f.profile d h,fun i =>
    ⟨f.location d i,?_,fun _ h => f.clock i h⟩⟩
  rw [prediction,f.location d,f.barrier d]
  exact f.observed i

end Fits

theorem examples :
    vacuum.Q 36 = 1/2 ∧ inverseSquare.Q 4 = 1/2 ∧
    Cap (vacuum.Pass 36 (vacuum.site 36 (by norm_num [vacuum])).rider) (3/7) ∧
    Cap (inverseSquare.Pass 4 (inverseSquare.site 4 (by norm_num [inverseSquare])).rider) (2/3) := by
  have v := vacuum.moving (x := 36) (by norm_num [vacuum])
  have w := inverseSquare.moving (x := 4) (by norm_num [inverseSquare])
  refine ⟨by norm_num [Exterior.Q,vacuum],by norm_num [Exterior.Q,inverseSquare],?_,?_⟩
  · convert v using 1
    norm_num [Exterior.Q,vacuum]
  · convert w using 1
    norm_num [Exterior.Q,inverseSquare]

end
end Theory.EventGeometry.Spherical
