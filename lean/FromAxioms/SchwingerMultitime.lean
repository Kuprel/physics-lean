import FromAxioms.SchwingerReconstruction
import FromAxioms.SchwingerDetection

/-!
# Connected four-point boundary for three times and four spatial positions

On the same weak interval as the Euclidean construction and its generated
dynamics there is a strictly ordered compact four-probe witness. All
three relative time displacements can be continued independently. Its
joint spacetime boundary is detected on every open time set near the
original spatial positions. Positive Euclidean slab widths remain fixed.
-/
namespace FromAxioms.SchwingerMultitime
open Filter Topology MeasureTheory
open BulkDistribution (Test)
open SchwingerProfiles (cumulant Gaps)
open SchwingerWindows (Window profile gap strict finish correlation Detected)
open SchwingerMoving (Space Joint joint)
open SchwingerParameters (Setup probes moment tube law)
open SchwingerDetection (Region)
open ThreePackets (shift)
open SmearFourth (Weak)
noncomputable section
variable {t : ℝ} (ht : Weak t) (b : Window)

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

theorem euclidean (x : Space) (s : Gaps) (p : ∀ i, 0 < s i) :
    tube ht (setup b) (shifted b x) (FiniteTube.axis s) =
      (SchwingerDefect.connected ht (displaced b x s) : ℂ) := by
  rw [SchwingerParameters.axis ht _ _ s p]
  change (SchwingerDefect.connected ht
    (SchwingerProfiles.positions (probes (setup b) (shifted b x)) (s+gap b)) : ℂ) = _
  rw [position]
  exact congrArg Complex.ofReal (SchwingerBoxes.translated ht (displaced b x s) (-finish b,0))

def spacetime : Joint := joint ht (setup b) (profile b).f

/-- Characterization by the actual displaced Euclidean cumulants and
a joint limit on Schwartz tests. -/
def Represents (L : Joint) :=
  ∃ W : Space → (Fin 3 → ℂ) → ℂ, (∀ x, SchwingerUniqueness.Regular (W x)) ∧
    (∀ x s, (∀ i, 0 < s i) → W x (FiniteTube.axis s) =
      (SchwingerDefect.connected ht (displaced b x s) : ℂ)) ∧
    ∀ p : SchwingerMoving.Test, Tendsto (fun y => ∫ x : Space, ∫ u : Gaps,
      p (x,u) * W x (FiniteEdge.point y u)) (𝓝[>] 0) (𝓝 (L p))

theorem represents : Represents ht b (spacetime ht b) :=
  ⟨fun x => tube ht (setup b) (shifted b x),fun x => SchwingerParameters.regular ht (setup b) (shifted b x),
    euclidean ht b,SchwingerMoving.boundary ht (setup b) (profile b).f⟩

theorem unique {L R : Joint} (h : Represents ht b L) (g : Represents ht b R) : L = R := by
  obtain ⟨W,a,v,l⟩ := h
  obtain ⟨Z,c,w,r⟩ := g
  have e (x : Space) := FiniteIdentity.identity (a x).analytic (c x).analytic
    (fun s p => (v x s p).trans (w x s p).symm)
  apply ContinuousLinearMap.ext
  intro p
  refine tendsto_nhds_unique ((l p).congr' ?_) (r p)
  filter_upwards [self_mem_nhdsWithin] with y hy
  have f (x : Space) (u : Gaps) :
      W x (FiniteEdge.point y u) = Z x (FiniteEdge.point y u) := e x (FiniteEdge.mem hy u)
  simp only [f]

theorem region (n : SchwingerDefect.connected ht b.f < 0) : Region (spacetime ht b) := by
  apply SchwingerDetection.region
  refine (SchwingerWindows.edges b ht n).2.2 _ ?_
  have r : moment ht (setup b) (profile b).f = correlation b ht :=
    funext (SchwingerWindows.match_gaps b ht)
  rw [← r]
  exact SchwingerParameters.represents ht _ _

structure Witness : Prop where
  compact : ∀ i, HasCompactSupport ⇑(b.f i)
  positive : ∀ i z, 0 ≤ b.f i z
  negative : SchwingerDefect.connected ht b.f < 0
  gaps : Detected (cumulant (profile b) ht)
  displacements : Detected (correlation b ht)
  joint_boundary : ∃! L, Represents ht b L
  support : ∀ L, Represents ht b L → Region L

theorem witness (hs : 2*t ≤ UniformClustering.radius) : ∃ w : Window, Witness ht w := by
  obtain ⟨w,c,p,n⟩ := SchwingerWindows.detect ht hs
  obtain ⟨u,v⟩ := SchwingerWindows.edges w ht n
  have r := represents ht w
  refine ⟨w,c,p,n,u,v,⟨_,r,fun _ h => unique ht w h r⟩,fun L h => ?_⟩
  rw [unique ht w h r]
  exact region ht w n

/-- One state supplies the Euclidean distributions, the massive dynamics,
the two-block matrix element and the multitime connected boundary. -/
theorem construction : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ h : Weak t,
    ∃ hs : 2*t ≤ UniformClustering.radius,
      SchwingerAxioms.Euclidean h (SchwingerFunctions.distribution h hs) ∧
      SchwingerReconstruction.Dynamics h hs ∧
      (∃ q : SchwingerBoxes.Split, SchwingerSignal.Signal h hs q ∧ SchwingerEdge.Detected h hs q) ∧
      ∃ w : Window, Witness h w := by
  obtain ⟨ε,p,h⟩ := SchwingerReconstruction.construction
  refine ⟨ε,p,fun t q => ?_⟩
  obtain ⟨ht,hs,e,d,r⟩ := h t q
  exact ⟨ht,hs,e,d,r,witness ht hs⟩

end
end FromAxioms.SchwingerMultitime
