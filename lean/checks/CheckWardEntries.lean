import checks.CheckWardConserved

/-!
# The conserved entries at spacetime separation (1+t,x)
-/
namespace WilsonPublicCheck.Stress
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Trace WilsonAxes
open Reflected.EuclideanData (placeFirst placeFirst_eq placeFirst_separated)
variable {z : Spacetime} {x : Points 2}

open Sparse

def mixed (T : Hierarchy C) :=
  WardRadial.tensor (WardRadial.primary (G T)) (WardRadial.correction (G T))

def traced (T : Hierarchy C) :=
  WardRadial.scalar (WardRadial.primary (G T)) (WardRadial.correction (G T))

theorem centered_radial (h : T.Reconstructed) (b : T.TraceTest) (a : TableLaws T)
    (W : T.StressWardLaws) (P : Phases T) (p : x ∈ WilsonFamily.separated 2) :
    (two (T:=T) T.centeredTrace T.centeredTrace x).re = (T.traceTwo ‖x 1-x 0‖).re := by
  have j : pairTags T = ![⟨4,T.centeredTrace⟩,⟨4,T.centeredTrace⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [two,← radial h b a W P p,Trace.correlation,j]

theorem trace_value (h : T.Reconstructed) (b : T.TraceTest) (a : TableLaws T)
    (W : T.StressWardLaws) (P : Phases T) {t : ℝ} (p : 0 < t) (u : Space) :
    traced T t u = (T.traceTwo (JointShell.distance t u)).re := by
  let r := JointShell.distance t u
  have q : 0 < r := JointShell.distance_pos p u
  have e : WardRadial.total t u = r^2 := (JointShell.distance_sq t u).symm
  have d : ‖placeFirst (WardRadial.along r) 1 - placeFirst (WardRadial.along r) 0‖ = r := by
    change ‖(0:Spacetime) - WardRadial.along r‖ = r
    rw [zero_sub,norm_neg,WardRadial.norm_along q]
  rw [traced,WardRadial.scalar,e,← (conserved h b a W).cov.traced q,
    sum_entry b a (WardRadial.along_ne q),centered_radial h b a W P
    (placeFirst_separated (WardRadial.along_ne q)),d]

theorem entry_value (h : T.Reconstructed) (b : T.TraceTest) (a : TableLaws T)
    (W : T.StressWardLaws) {t : ℝ} {u : Space} (p : 0 < t)
    (e : ‖z‖ = JointShell.distance t u) (q : time z ^ 2 = (1+t)^2) :
    G T z timeAxis timeAxis = mixed T t u := by
  have n : z ≠ 0 := norm_pos_iff.mp (e.trans_gt (JointShell.distance_pos p u))
  have r : z WardRadial.last ^ 2 = (1+t)^2 := q
  rw [(conserved h b a W).cov.temporal n,e,JointShell.distance_sq,r,
    add_sub_cancel_left,mixed,WardRadial.tensor,WardRadial.total]

theorem right_shift (h : T.Reconstructed) (P : Phases T)
    (s : StrictMono fun i => time (x i)) (i j : Axis) :
    (two (T:=T) (T.stress i j) T.centeredTrace x).re = G T (x 0-x 1) i j := by
  have e : x + offset 2 (-x 1) = placeFirst (x 0-x 1) := by
    apply unpack.injective
    change (x 0 + -x 1, x 1 + -x 1) = (x 0-x 1,0)
    rw [add_neg_cancel,sub_eq_add_neg]
  rw [← common_shift h P _ _ s (-x 1),e]
  rfl

theorem left_shift (h : T.Reconstructed) (P : Phases T)
    (s : StrictMono fun i => time (x i)) (i j : Axis) :
    (two (T:=T) T.centeredTrace (T.stress i j) x).re = G T (x 1-x 0) i j := by
  let y := x + offset 2 (-x 0)
  have q : StrictMono fun i => time (y i) := fun _ _ k => add_lt_add_left (s k) (time (-x 0))
  have e : Trace.exchange y = placeFirst (x 1-x 0) := by
    apply unpack.injective
    change (Trace.exchange y 0, Trace.exchange y 1) = (x 1-x 0,0)
    rw [show Trace.exchange y 0 = y 1 by simp [Trace.exchange],
      show Trace.exchange y 1 = y 0 by simp [Trace.exchange]]
    change (x 1 + -x 0, x 0 + -x 0) = (x 1-x 0,0)
    rw [add_neg_cancel,sub_eq_add_neg]
  rw [← common_shift h P _ _ s (-x 0),flip h _ _ (strict_separated q),e]
  rfl

end
end WilsonPublicCheck.Stress

#print axioms WilsonPublicCheck.Stress.mixed
#print axioms WilsonPublicCheck.Stress.traced
#print axioms WilsonPublicCheck.Stress.centered_radial
#print axioms WilsonPublicCheck.Stress.trace_value
#print axioms WilsonPublicCheck.Stress.entry_value
#print axioms WilsonPublicCheck.Stress.right_shift
#print axioms WilsonPublicCheck.Stress.left_shift
