import math.D3Constraint
import math.SingletDynamics
import math.SlaterGrade

/-!
# The constraint is preserved by geometric time

The rotation on all brane waves restricts to the constrained
Hilbert space. Its action is matched on a dense polynomial space
and therefore on the full completion.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator QuantumField InvariantFlow
open scoped Classical
variable {N : ℕ}

def phaseTable (N : ℕ) (t : ℝ) : Module.End ℂ (Table N) :=
  Finsupp.linearCombination ℂ fun a => phase (-t * indexDegree a) • ket a

theorem phase_ket (t : ℝ) (a : Diagram N) :
    phaseTable N t (ket a) = phase (-t * indexDegree a) • ket a := by
  simp [phaseTable,ket,Finsupp.linearCombination_single]

theorem action_signal (t : ℝ) (x : Table N) :
    (Giant.evolution positiveCharge).U t (signal N x) = signal N (phaseTable N t x) := by
  induction x using table_induction with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | scale c x h => rw [map_smul,map_smul,h,map_smul,map_smul]
  | atom a =>
    rw [phase_ket,map_smul,signal_ket,map_smul]
    have d := BosonLevels.on_basis (indexDegree (P := positiveCharge)) a t
    rw [Giant.evolution,d,smul_comm]

theorem action_polynomial (t : ℝ) (x : Table N) :
    expand N (phaseTable N t x) =
      phase (t * ground N) • dilate (phase (-t)) (expand N x) := by
  induction x using table_induction with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,smul_add]
  | scale c x h => rw [map_smul,map_smul,h,map_smul,map_smul,smul_comm]
  | atom a =>
    rw [phase_ket,map_smul,expand_ket,state,dilate_homogeneous _ (Slater.det_grade _),
      levels,total_weight,phase_pow,smul_smul,← phase_add]
    congr 2
    push_cast
    ring

def moved (t : ℝ) (x : constrained N) := (identify N).symm (turn t (identify N x))

theorem moved_eq (t : ℝ) (x : constrained N) : (moved t x).val = phaseTable N t x.val := by
  apply faithful
  rw [← diagonal,moved,LinearEquiv.apply_symm_apply,action_polynomial,← diagonal,
    radial_dilate,smul_smul,phase_pow,← phase_add,neg_mul,add_neg_cancel,
    show phase 0 = 1 by simp [phase],one_smul]
  rfl

theorem action_inside (t : ℝ) (x : constrained N) :
    (Giant.evolution positiveCharge).U t (inside N x) = inside N (moved t x) := by
  change (Giant.evolution positiveCharge).U t (signal N x.val) = signal N (moved t x).val
  rw [moved_eq,action_signal]

theorem invariant (N : ℕ) :
    Stable (Giant.evolution positiveCharge)
      (ClosedImage.space (V := ↥(constrained N)) (H := ↥(Waves N)) (inside N)) := by
  have h := stable_image (V := ↥(constrained N)) (E := ↥(Waves N))
    (Giant.evolution positiveCharge) (inside N) (fun t x => ⟨moved t x,action_inside t x⟩)
  exact h

def flow (N : ℕ) : Stone.Flow (Space N) := InvariantFlow.restrict (invariant N)

theorem vector_time (t : ℝ) (x : constrained N) :
    (flow N).U t (vector N x) = vector N (moved t x) :=
  Subtype.ext (action_inside t x)

theorem time (t : ℝ) (v : Space N) :
    transform N ((flow N).U t v) = (matrixFlow N).U t (transform N v) := by
  have total := ClosedImage.total (V := ↥(constrained N)) (H := ↥(Waves N)) (inside N)
  refine CyclicIsometry.determine total
    (A := (transform N).toLinearIsometry.comp ((flow N).U t).toLinearIsometry)
    (B := ((matrixFlow N).U t).toLinearIsometry.comp (transform N).toLinearIsometry)
    (fun x => ?_) v
  change transform N ((flow N).U t (vector N x)) = (matrixFlow N).U t (transform N (vector N x))
  rw [vector_time,unitary_image,unitary_image,flow_matrix,moved,LinearEquiv.apply_symm_apply]

end
end Theory.Giant.Sea
