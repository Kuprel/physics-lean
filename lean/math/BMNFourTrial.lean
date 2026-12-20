import math.BMNFourShell
import math.BMNThreeContact

/-!
# A wave with an exact endpoint correction for rational scattering
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open Matrix ThreeLoop Real
variable {J n : ℕ} {g x : ℝ}

def front (J : ℕ) (x : ℝ) := cos ((J:ℝ)*x)

def step (J : ℕ) := first J *ᵥ edge J
def step₂ (J : ℕ) := first J *ᵥ step J
def step₃ (J : ℕ) := first J *ᵥ step₂ J

def near (J : ℕ) (t p x : ℝ) := weight t p • standing J x +
  (t*edgeSize p (front J x)) • edge J

def nextSize (t p k : ℝ) := edgeSize p k*(bulkRate t p-8)/16

def wave (J : ℕ) (t p x : ℝ) := near J t p x +
  (t^2*nextSize t p (front J x)) • step J

def offset (t p : ℝ) := p + bulkRate t p*(3-bulkRate t p/4) + 4

def trace (t p k : ℝ) := edgeSize p k*(4+t*offset t p)

theorem near_even (J : ℕ) (t p x : ℝ) : EvenLine (near J t p x) :=
  ((standing_even _ _).smul _).add ((edge_even J).smul _)

theorem wave_even (J : ℕ) (t p x : ℝ) : EvenLine (wave J t p x) :=
  (near_even J t p x).add ((first_even (edge_even J)).smul _)

theorem second_step (hJ : 3 ≤ J) : read (step₂ J) 0 = 32 := by
  have j : 2 ≤ J := by omega
  rw [step₂,first_zero j,step,force_zero j,first_one j,edge_zero,read_at _ (by omega : 1 ≤ J),
    read_at _ j]
  norm_num [edge,show 1 ≠ J by omega,show 2 ≠ J by omega]

theorem second_on_step (hJ : 3 ≤ J) :
    second J *ᵥ step J = (-1/4:ℝ) • step₃ J - (8:ℝ) • step J := by
  rw [contact,boundary_even (first_even (show EvenLine (step J) from first_even (edge_even J))),
    show first J *ᵥ step J = step₂ J from rfl,second_step hJ,mulVec_smul]
  change (-1/4:ℝ) • (step₃ J + (32:ℝ) • step J) = _
  module

theorem near_action (hJ : 2 ≤ J) (hg : 0 < g) (s : Bethe.Solution J n g 0 x) :
    let t := factor J*g
    let p := slope J g x
    first J *ᵥ near J t p x = bulkRate t p • near J t p x +
      (t*edgeSize p (front J x)) • step J := by
  dsimp only
  have e := endpoint (by omega : 0 < J) hg s
  dsimp only at e
  rw [near,mulVec_add,mulVec_smul,mulVec_smul,PlaneWave.residual hJ,smul_add,
    smul_smul _ (mismatch _ _),e,← dispersion (by omega : 0 < J) hg]
  unfold step front
  module

theorem near_trace (hJ : 2 ≤ J) (t p x : ℝ) :
    read (bulkRate t p • near J t p x + (t*edgeSize p (front J x)) • step J) 0 =
      trace t p (front J x) := by
  simp only [near,read_add,read_scale,standing_zero,edge_zero,step,force_zero hJ,
    trace,weight,edgeSize,front,offset,bulkRate]
  ring

end
end Theory.PlaneWave.FourLoop
