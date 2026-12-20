import math.EventHiddenWeight

/-!
# Exact agreement of selected images in both directions

Select any nonnegative offset at any source and observer.
For each sense of travel, include the original deflection and
duration kernels and the radial duration. The old impact solves
the new interception equation and is its unique solution.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Optics

structure Shot (G : Exterior) where
  flash : Flash G
  offset : ℝ
  pos : 0 ≤ offset

namespace Shot

variable {G : Exterior} (S : Shot G) (U : Factor G)

def receiver (b : Bool) := if b then U.co S.flash else U.counter S.flash
def ray (b : Bool) := (S.receiver U b).impact S.offset

theorem valid (b : Bool) : Valid G (S.ray U b) :=
  (S.receiver U b).valid S.pos

def rows (b : Bool) : Fin 3 → Kernel :=
  ![time U S.flash (zero_valid G),time U S.flash (S.valid U b),
    angle U S.flash (S.valid U b)]

def Same (V : Factor G) := V.duration S.flash 0 = U.duration S.flash 0 ∧
  ∀ b, S.ray V b = S.ray U b ∧
    V.bend S.flash (S.ray V b) = U.bend S.flash (S.ray U b) ∧
    (S.receiver V b).arrival S.offset = (S.receiver U b).arrival S.offset

theorem phase (b : Bool) (v : ℝ) :
    (S.receiver U b).phase v = U.bend S.flash v -
    (if b then S.flash.ω else -S.flash.ω) * (U.duration S.flash v - U.duration S.flash 0) := by
  cases b <;> rfl

theorem arrives (b : Bool) :
    (S.receiver U b).arrival S.offset = U.duration S.flash (S.ray U b) := by
  cases b <;> rfl

theorem exact_images {R : ℝ} {f : jets R} (h : Good f)
    (a : ∀ b i, (S.rows U b i).read R f = 0) : S.Same U (altered U f h) := by
  have x := same_duration (U:=U) (F:=S.flash) h (zero_valid G) (a true 0)
  refine ⟨x,fun b => ?_⟩
  have y := same_duration (U:=U) (F:=S.flash) h (S.valid U b) (a b 1)
  have z := same_bend (U:=U) (F:=S.flash) h (S.valid U b) (a b 2)
  have m : (S.receiver (altered U f h) b).phase (S.ray U b) = S.offset := by
    rw [S.phase,z,y,x,← S.phase]
    exact (S.receiver U b).solves S.pos
  have w : S.ray (altered U f h) b = S.ray U b :=
    (((S.receiver _ b).unique S.pos (S.valid U b)).mp m).symm
  rw [S.arrives,S.arrives,w]
  exact ⟨rfl,z,y⟩

end Shot

variable {ι : Type*} {G : Exterior} (U : Factor G) (S : ι → Shot G)

def rows (i : ι × Bool × Fin 3) := (S i.1).rows U i.2.1 i.2.2
def sites (i : ι) := (S i).flash.o

def MatchAll (V : Factor G) := ∀ i, (S i).Same U V

theorem all_images {R : ℝ} {f : jets R} (h : Good f) (a : Silent (rows U S) (sites S) f) :
    MatchAll U S (altered U f h) :=
  fun i => (S i).exact_images U h (fun b j => a.1 (i,b,j))

theorem unchanged_sites {R : ℝ} {f : jets R} (h : Good f) (a : Silent (rows U S) (sites S) f) :
    ∀ i, sites S i ≠ R → (altered U f h).D (sites S i) = U.D (sites S i) ∧
      (altered U f h).E (sites S i) = U.E (sites S i) :=
  fun i p => unchanged _ _ (a.2 i p)

end
end Theory.EventGeometry.Spherical.Radial.Perturb
