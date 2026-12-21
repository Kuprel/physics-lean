import checks.CheckTraceAxis
import math.WilsonAxes

/-!
# Rotation invariance of the centered stress pair

The identity insertion is removed before using orthogonal covariance.
There is no assumption about how a rotation acts on the grade-four
representative of the identity.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open WilsonAxes

theorem contraction (R : Ward.Rotation) (i j : Axis) :
    (∑ a, ((R.val i a * R.val j a : ℝ) : ℂ)) = if i = j then 1 else 0 := by
  have h := congrArg (fun M : Matrix Axis Axis ℝ => M i j)
    (Matrix.mem_unitaryGroup_iff.mp R.property)
  simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,star_trivial,Matrix.one_apply] at h
  rw [← Complex.ofReal_sum,h]
  split <;> simp

theorem invariant (W : T.StressWardLaws) (R : Ward.Rotation) :
    W.act 4 R T.stressTrace = T.stressTrace := by
  rw [stressTrace,map_sum]
  simp_rw [W.tensor]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,contraction]
  simp

def vacuumValue (T : Hierarchy C) :=
  T.correlation (some T.selected) (fun _ : Fin 1 => ⟨4,T.stressTrace⟩) 0

def onePoint (u : T.Field 4) (x : Spacetime) :=
  T.correlation (some T.selected) (fun _ : Fin 1 => ⟨4,u⟩) (WithLp.toLp 2 fun _ => x)

def two (u v : T.Field 4) (x : Points 2) :=
  T.correlation (some T.selected) ![⟨4,u⟩,⟨4,v⟩] x

theorem centered_one (b : T.TraceTest) (a : TableLaws T) (x : Spacetime) :
    onePoint (T := T) T.centeredTrace x = onePoint (T := T) T.stressTrace x -
      vacuumValue T := by
  let z : Points 1 := WithLp.toLp 2 fun _ => x
  have hz : z ∈ WilsonFamily.separated 1 := fun i j _ => Subsingleton.elim i j
  let v : Fin 0 → T.Tag := Fin.elim0
  obtain ⟨L,e⟩ := b.linearInsertion (some T.selected) z hz v
  have k (u : T.Field 4) : L u = onePoint (T := T) u x := by
    rw [e]
    have p : Fin.cons (α := fun _ => T.Tag) (⟨4,u⟩ : T.Tag) v = fun _ => ⟨4,u⟩ := by
      funext i
      fin_cases i
      rfl
    rw [p]
    rfl
  have j : L T.unitAtFour = 1 := by
    rw [e,b.unitInsertion _ _ hz,a.empty]
  rw [← k,centeredTrace,map_sub,map_smul,j,smul_eq_mul,mul_one,k]
  rfl

theorem centered_two (b : T.TraceTest) {x : Points 2} (p : x ∈ WilsonFamily.separated 2)
    (u : T.Field 4) :
    two (T := T) T.centeredTrace u x =
      two (T := T) T.stressTrace u x - vacuumValue T * onePoint (T := T) u (x 1) := by
  let v : Fin 1 → T.Tag := fun _ => ⟨4,u⟩
  obtain ⟨L,e⟩ := b.linearInsertion (some T.selected) x p v
  have k (y : T.Field 4) : L y = two (T := T) y u x := by
    rw [e]
    have j : Fin.cons (α := fun _ => T.Tag) (⟨4,y⟩ : T.Tag) v = ![⟨4,y⟩,⟨4,u⟩] := by
      funext i
      fin_cases i <;> rfl
    rw [j]
    rfl
  have j : L T.unitAtFour = onePoint (T := T) u (x 1) := by
    rw [e,b.unitInsertion _ _ p]
    have z : (fun i : Fin 1 => x i.succ) = fun _ => x 1 := by
      funext i
      fin_cases i
      rfl
    rw [z]
    rfl
  rw [← k,centeredTrace,map_sub,map_smul,j,smul_eq_mul,k]
  rfl

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.contraction
#print axioms WilsonPublicCheck.Trace.invariant
#print axioms WilsonPublicCheck.Trace.vacuumValue
#print axioms WilsonPublicCheck.Trace.onePoint
#print axioms WilsonPublicCheck.Trace.two
#print axioms WilsonPublicCheck.Trace.centered_one
#print axioms WilsonPublicCheck.Trace.centered_two
