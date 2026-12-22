import math.EventFlashWindows
import math.EventNormalLocation

/-!
# A timed prediction from an untimed survey

No source radius or starting angle is given. Two reference clocks
with finite error budgets and two aligned probabilities at the third
clock predict the early gaps in both streams of a possible flash.
-/
namespace Theory.EventGeometry.Spherical.Optics.Flash
noncomputable section
open Real Set Orbital JacobiEvolution.Coupled

variable {G : Exterior} {E : Type*} {P : E → Snapshot} {i j : E} {Q : Mat} {t d : ℝ}
  (F : Flash G)

def Forecast (d : ℝ) :=
  Spacing (F.withMotion d) F.longer ∧ Spacing (F.against d) F.shorter ∧
  (32.77 < F.longer ∧ F.longer < 33.03) ∧ (22.24 < F.shorter ∧ F.shorter < 22.37) ∧
  (∀ k ≥ 1, (30.84 < F.withMotion d k ∧ F.withMotion d k < 33.03) ∧
    (20.97 < F.against d k ∧ F.against d k < 22.37)) ∧
  (∀ k ≥ 3, (32.54 < F.withMotion d k ∧ F.withMotion d k < 33.03) ∧
    (22.09 < F.against d k ∧ F.against d k < 22.37))

end
end Theory.EventGeometry.Spherical.Optics.Flash
