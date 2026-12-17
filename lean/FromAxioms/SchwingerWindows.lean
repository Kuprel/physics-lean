import FromAxioms.SchwingerProfiles

/-!
# Independent shifts of four ordered probes

Record actual support intervals and their strict separations. Recenter
each probe in its own slab. The three gaps in the chain are the three
separations plus the independent displacements of successive probes.
-/
namespace FromAxioms.SchwingerWindows
open Filter Topology
open BulkDistribution (Plane Test)
open PlaneReflection (θ reflect)
open ChainFields (sources)
open ThreePackets (shift)
open SchwingerProfiles (Profile Gaps positions cumulant)
open SmearFourth (Weak)
noncomputable section

structure Window where
  f : Fin 4 → Test
  start : Fin 4 → ℝ
  width : Fin 4 → ℝ
  pos : ∀ i, 0 < width i
  located : ∀ i z, f i z ≠ 0 → start i ≤ z.1 ∧ z.1 ≤ start i + width i
  order : ∀ i j, i < j → start i + width i < start j

variable (b : Window)

def gap (i : Fin 3) := b.start i.succ - (b.start i.castSucc + b.width i.castSucc)

theorem strict (i : Fin 3) : 0 < gap b i :=
  sub_pos.mpr (b.order _ _ Fin.castSucc_lt_succ)

def finish := b.start 0 + b.width 0

def recenter (i : Fin 4) : Test :=
  if i = 0 then reflect (shift (-finish b) (b.f 0)) else shift (-b.start i) (b.f i)

theorem supported (i : Fin 4) (z : Plane) (e : recenter b i z ≠ 0) :
    z.1 ∈ Set.Icc 0 (b.width i) := by
  by_cases h : i = 0
  · subst i
    rw [recenter,if_pos rfl] at e
    obtain ⟨l,u⟩ := b.located 0 (θ z - (-finish b,0)) e
    change b.start 0 ≤ -z.1 - -finish b at l
    change -z.1 - -finish b ≤ b.start 0 + b.width 0 at u
    unfold finish at l u
    constructor <;> linarith
  rw [recenter,if_neg h] at e
  obtain ⟨l,u⟩ := b.located i (z - (-b.start i,0)) e
  change b.start i ≤ z.1 - -b.start i at l
  change z.1 - -b.start i ≤ b.start i + b.width i at u
  constructor <;> linarith

def profile : Profile where
  width := b.width
  pos := b.pos
  f i := ⟨recenter b i,fun z h => by_contra fun q => h (supported b i z q)⟩

/-- Add one time displacement after each cut. -/
def move (f : Fin 4 → Test) (s : Gaps) : Fin 4 → Test :=
  ![f 0,shift (s 0) (f 1),shift (s 0 + s 1) (f 2),shift (s 0 + s 1 + s 2) (f 3)]

theorem origin (f : Fin 4 → Test) : move f 0 = f := by
  have h (g : Test) : shift 0 g = g := by
    ext x
    exact congrArg g (sub_zero x)
  funext i
  fin_cases i <;> simp [move,h]

theorem placed (s : Gaps) :
    positions (profile b) (s + gap b) = fun i => shift (-finish b) (move b.f s i) := by
  have g0 : gap b 0 = b.start 1 - (b.start 0 + b.width 0) := rfl
  have g1 : gap b 1 = b.start 2 - (b.start 1 + b.width 1) := rfl
  have g2 : gap b 2 = b.start 3 - (b.start 2 + b.width 2) := rfl
  funext i
  fin_cases i
  · let g := shift (-finish b) (b.f 0)
    change reflect (reflect g) = g
    ext x
    change g (- -x.1,x.2) = g x
    rw [neg_neg]
  · change shift (s 0 + gap b 0) (shift (-b.start 1) (b.f 1)) =
      shift (-finish b) (shift (s 0) (b.f 1))
    rw [ThreePackets.compose,ThreePackets.compose,g0,finish]
    congr 1
    ring
  · change shift (s 0 + gap b 0 + b.width 1 + (s 1 + gap b 1)) (shift (-b.start 2) (b.f 2)) =
      shift (-finish b) (shift (s 0+s 1) (b.f 2))
    rw [ThreePackets.compose,ThreePackets.compose,g0,g1,finish]
    congr 1
    ring
  · change shift (s 0 + gap b 0 + b.width 1 + (s 1 + gap b 1) + b.width 2 +
      (s 2 + gap b 2)) (shift (-b.start 3) (b.f 3)) =
      shift (-finish b) (shift (s 0+s 1+s 2) (b.f 3))
    rw [ThreePackets.compose,ThreePackets.compose,g0,g1,g2,finish]
    congr 1
    ring

variable {t : ℝ} (ht : Weak t)

def correlation (s : Gaps) := (SchwingerDefect.connected ht (move b.f s) : ℂ)

theorem match_gaps (s : Gaps) :
    cumulant (profile b) ht (s + gap b) = correlation b ht s := by
  unfold cumulant correlation
  rw [placed]
  exact congrArg Complex.ofReal (SchwingerBoxes.translated ht (move b.f s) (-finish b,0))

theorem actual : cumulant (profile b) ht (gap b) = (SchwingerDefect.connected ht b.f : ℂ) := by
  simpa only [zero_add,correlation,origin] using match_gaps b ht 0

theorem continuation : SchwingerTube.Continues (correlation b ht) :=
  ((SchwingerProfiles.analytic (profile b) ht).delay (fun i => (strict b i).le)).congr
    fun s _ => match_gaps b ht s

variable (hs : 2*t ≤ UniformClustering.radius)

include hs in
theorem detect : ∃ b : Window, (∀ i, HasCompactSupport ⇑(b.f i)) ∧
    (∀ i z, 0 ≤ b.f i z) ∧ SchwingerDefect.connected ht b.f < 0 := by
  obtain ⟨a,p⟩ := SchwingerBoxes.detect ht hs
  let σ := Tuple.sort a.center
  have m : StrictMono (a.center ∘ σ) := (Tuple.monotone_sort a.center).strictMono_of_injective
    (a.distinct.comp σ.injective)
  let b : Window := {
    f := a.f ∘ σ
    start := fun i => a.center (σ i) - a.rad
    width := fun _ => a.rad + a.rad
    pos := fun _ => add_pos a.pos a.pos
    located := by
      intro i z h
      obtain ⟨l,u⟩ := abs_le.mp (a.near (σ i) z h)
      constructor <;> linarith
    order := by
      intro i j h
      linarith only [a.gap (σ i) (σ j) (m h)] }
  refine ⟨b,fun i => a.compact (σ i),fun i => a.nonneg (σ i),?_⟩
  change SchwingerDefect.connected ht (a.f ∘ σ) < 0
  rwa [SchwingerBoxes.permute]

open FiniteIdentity (Distribution Moments Represents)
open SchwingerUniqueness (FullSupport)

def Detected (M : Moments (Fin 3)) : Prop :=
  (∃! L, Represents M L) ∧ ∀ L, Represents M L → FullSupport L

theorem detected {M : Moments (Fin 3)} (a : SchwingerTube.Continues M)
    {s : Gaps} (p : ∀ i, 0 < s i) (w : M s ≠ 0) : Detected M :=
  ⟨a.canonical,fun _ l => a.detects l p w⟩

/-- Both the raw gap variables and the added displacements have a
unique boundary with full support. No extra positive shift is needed. -/
theorem edges (h : SchwingerDefect.connected ht b.f < 0) :
    Detected (cumulant (profile b) ht) ∧ Detected (correlation b ht) := by
  have a := SchwingerProfiles.analytic (profile b) ht
  have w : cumulant (profile b) ht (gap b) ≠ 0 := by
    rw [actual]
    exact Complex.ofReal_ne_zero.mpr h.ne
  obtain ⟨s,p,n⟩ := a.shift_nonzero (strict b) w
  rw [match_gaps] at n
  exact ⟨detected a (strict b) w,detected (continuation b ht) p n⟩

end
end FromAxioms.SchwingerWindows
