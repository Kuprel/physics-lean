import math.BMNFourTrial

/-!
# Propagating the corrected wave through three loop orders
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open Matrix ThreeLoop
variable {J : ℕ} {u : Line J} {a t h T : ℝ}

/-- The two scalar traces needed for powers and wall terms. -/
structure TraceData (u : Line J) (a t h T : ℝ) : Prop where
  even : EvenLine u
  act : first J *ᵥ u = a • u + (t*h) • step J
  val : read (first J *ᵥ u) 0 = T

def outerTrace (a t h T : ℝ) := (3/2-a/8)*T-4*t*h

theorem near_data {n : ℕ} {g x : ℝ} (hJ : 2 ≤ J) (hg : 0 < g)
    (s : Bethe.Solution J n g 0 x) :
    let t := factor J*g
    let p := slope J g x
    let k := front J x
    TraceData (near J t p x) (bulkRate t p) t (edgeSize p k) (trace t p k) := by
  dsimp only
  refine ⟨near_even _ _ _ _,near_action hJ hg s,?_⟩
  rw [near_action hJ hg s,near_trace hJ]

namespace TraceData

variable (d : TraceData u a t h T)
include d

theorem square :
    first J *ᵥ first J *ᵥ u = a • (first J *ᵥ u) + (t*h) • step₂ J := by
  rw [d.act,mulVec_add,mulVec_smul,mulVec_smul,← d.act]
  rfl

theorem first_contact (hJ : 2 ≤ J) : wall J 1 ⬝ᵥ u = T/2 := by
  rw [wall_one hJ,smul_dotProduct,← paired,edge_dot hJ (first_even d.even),d.val,smul_eq_mul]
  ring

theorem second_contact (hJ : 3 ≤ J) : wall J 2 ⬝ᵥ u = outerTrace a t h T := by
  have j : 2 ≤ J := by omega
  rw [wall_two j,add_dotProduct,smul_dotProduct,smul_dotProduct,← paired,← paired,← paired,
    edge_dot j (first_even d.even),edge_dot j (first_even (first_even d.even)),
    d.square,read_add,read_scale,read_scale,second_step hJ,d.val]
  simp only [outerTrace,smul_eq_mul]
  ring

theorem second_action :
    second J *ᵥ u = (-a^2/4) • u + (-(a*t*h+T)/4) • step J + (-t*h/4) • step₂ J := by
  rw [contact,boundary_even (first_even d.even),d.val,d.square,d.act,mulVec_smul]
  unfold step
  module

theorem third_action (hJ : 3 ≤ J) :
    third J *ᵥ u = (a^3/8) • u +
      (5*T/2-3*outerTrace a t h T/2+t*h*a^2/8) • step J +
      ((outerTrace a t h T+t*h*a)/8) • step₂ J + (t*h/8) • step₃ J := by
  have j : 2 ≤ J := by omega
  rw [third,cube,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
    outer_apply,outer_apply,d.first_contact j,d.second_contact hJ,wall_one j,wall_two j,
    ← mulVec_mulVec,← mulVec_mulVec,d.square,mulVec_add,mulVec_smul,mulVec_smul,d.square,d.act]
  unfold step₃ step₂ step
  module

end TraceData

end
end Theory.PlaneWave.FourLoop
