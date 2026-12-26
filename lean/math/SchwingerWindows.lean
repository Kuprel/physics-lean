import math.SchwingerProfiles

/-!
# Independent shifts of four ordered probes

Record actual support intervals and their strict separations. Recenter
each probe in its own slab. The three gaps in the chain are the three
separations plus the independent displacements of successive probes.
-/
namespace Theory.SchwingerWindows
open Filter Topology
open BulkDistribution (Plane Test)
open PlaneReflection (θ reflect)
open ChainFields (sources)
open ThreePackets (shift)
open SchwingerProfiles (Profile Gaps positions)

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
    rw [recenter,ite_eq_left rfl] at e
    obtain ⟨l,u⟩ := b.located 0 (θ z - (-finish b,0)) e
    change b.start 0 ≤ -z.1 - -finish b at l
    change -z.1 - -finish b ≤ b.start 0 + b.width 0 at u
    unfold finish at l u
    constructor <;> linarith
  rw [recenter,ite_eq_right h] at e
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

variable {t : ℝ}

open FiniteIdentity (Distribution Moments Represents)
open SchwingerUniqueness (FullSupport)

def Detected (M : Moments (Fin 3)) : Prop :=
  (∃! L, Represents M L) ∧ ∀ L, Represents M L → FullSupport L

theorem detected {M : Moments (Fin 3)} (a : SchwingerTube.Continues M)
    {s : Gaps} (p : ∀ i, 0 < s i) (w : M s ≠ 0) : Detected M :=
  ⟨a.canonical,fun _ l => a.detects l p w⟩

end
end Theory.SchwingerWindows
