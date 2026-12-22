import math.SchwingerReconstruction
import math.SchwingerDetection

/-!
# Connected four-point boundary for three times and four spatial positions

On the same weak interval as the Euclidean construction and its generated
dynamics there is a strictly ordered compact four-probe witness. All
three relative time displacements can be continued independently. Its
joint spacetime boundary is detected on every open time set near the
original spatial positions. Positive Euclidean slab widths remain fixed.
-/
namespace Theory.SchwingerMultitime
open Filter Topology MeasureTheory
open BulkDistribution (Test)
open SchwingerProfiles (Gaps)
open SchwingerWindows (Window profile gap strict finish Detected)
open SchwingerMoving (Space Joint)
open SchwingerParameters (Setup probes)
open SchwingerDetection (Region)
open ThreePackets (shift)

noncomputable section
variable {t : ℝ} (b : Window)

def setup : Setup := ⟨b.width,b.pos,gap b,fun i => (strict b i).le⟩

def translate (r : ℝ) (f : Test) := SchwartzMoves.move (0,r) f

theorem commute (r s : ℝ) (f : Test) : shift s (translate r f) = translate r (shift s f) := by
  ext z
  exact congrArg f (sub_right_comm z (s,0) (0,r))

theorem reflect (r : ℝ) (f : Test) :
    PlaneReflection.reflect (translate r f) = translate r (PlaneReflection.reflect f) := by
  ext z
  change f (-z.1-0,z.2-r) = f (-(z.1-0),z.2-r)
  rw [sub_zero,sub_zero]

def displaced (x : Space) (s : Gaps) : Fin 4 → Test :=
  fun i => translate (x i) (SchwingerWindows.move b.f s i)

def shifted (x : Space) := SchwingerMoving.move (setup b) (profile b).f x

theorem position (x : Space) (s : Gaps) :
    SchwingerProfiles.positions (probes (setup b) (shifted b x)) (s + gap b) =
      fun i => shift (-finish b) (displaced b x s i) := by
  funext i
  have h : SchwingerProfiles.positions (probes (setup b) (shifted b x)) (s + gap b) i =
      translate (x i) (SchwingerProfiles.positions (profile b) (s+gap b) i) := by
    fin_cases i
    · exact reflect _ _
    · exact commute _ _ _
    · exact commute _ _ _
    · exact commute _ _ _
  rw [h,SchwingerWindows.placed,← commute]
  rfl

end
end Theory.SchwingerMultitime
