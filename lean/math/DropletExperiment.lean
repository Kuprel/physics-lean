import math.DropletReadout
import math.GraphRecovery
import math.TraceDuality

/-!
# An experiment specified by interior scalar data alone

The bulk inputs are the particle Hilbert space, filled state, free
evolution and positive-height scalar field. The protocol specifies
all readings through measured derivatives. The extension by zero
outside positive heights makes the family unique on the real line.
-/
namespace Theory.FiniteHolography
noncomputable section
set_option autoImplicit false
open MatrixOscillator Droplet.Multipole Filter Topology
open scoped InnerProductSpace
open Real (pi)

abbrev Data (n : ℕ) := ℕ → ℝ → ParticleSpace n →L[ℂ] ParticleSpace n

variable {n : ℕ}

def Reads (D : Data n) : Prop :=
  ∀ (k : ℕ) (y : ℝ) (u v : ParticleSpace n),
    (pi:ℂ)*⟪u,D k y v⟫_ℂ =
      if 0 < y then reading (sample n (Droplet.particleBulk n) u v) k y else 0

def channel (D : Data n) (a : Letter n) (y : ℝ) :=
  if a.2 then D (order a) y else (D (order a) y).adjoint

def observed (D : Data n) (y : ℝ) (i : FieldGraph.Probe (Letter n)) :=
  GraphDictionary.block (GraphLimit.graph (channel D i.1 y)) i.2.1 i.2.2

def observable (D : Data n) (i : FieldGraph.Probe (Letter n)) (x : ParticleSpace n) :=
  limUnder atTop (fun y => observed D y i x)

def response (D : Data n) (J : Current n) (y : ℝ) :=
  CompactDrive.functional (particleFlow n) (observed D y) (filled n) J

def bulkZ (D : Data n) (J : Current n) := limUnder atTop (response D J)

def follows (D : Data n) (a : Letter n) (x z : ParticleSpace n) :=
  GraphLimit.Attained (channel D a) x z

theorem contraction (D : Data n) (y : ℝ) (i : FieldGraph.Probe (Letter n))
    (x : ParticleSpace n) : ‖observed D y i x‖ ≤ ‖x‖ :=
  GraphDictionary.contraction _ _ _ _

theorem channel_adjoint (D : Data n) (a : Letter n) (y : ℝ) :
    (channel D a y).adjoint = channel D (flip a) y := by
  rcases a with ⟨i,_|_⟩ <;> simp [channel,MatrixOscillator.flip,order]

theorem Reads.ext {D E : Data n} (h : Reads D) (g : Reads E) : D = E := by
  funext k y
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    ((h k y u v).trans (g k y u v).symm)

def measurements (n : ℕ) : Data n := fun k y =>
  if 0 < y then instrument (particleOccupation n) k y else 0

theorem calibrated (n : ℕ) [NeZero n] : Reads (measurements n) := by
  intro k y u v
  by_cases h : 0 < y
  · rw [measurements,ite_eq_left h,ite_eq_left h,particle_reading k h]
  simp [measurements,h]

theorem unique_data (n : ℕ) [NeZero n] : ∃! D : Data n, Reads D :=
  ⟨measurements n,calibrated n,fun _ e => e.ext (calibrated n)⟩

end
end Theory.FiniteHolography
