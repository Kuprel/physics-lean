import checks.CheckWardBilinear
import math.WardRadialColumn

/-!
# Rotating one stress tensor and one centered trace

Remove the identity term before rotating. The remaining two-point
moment and the one-point subtraction transform with the same tensor.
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

theorem rotate_one (W : T.StressWardLaws) (R : Ward.Rotation) (u : T.Field 4) (z : Spacetime) :
    onePoint (T:=T) (W.act 4 R u) (rot R z) = onePoint (T:=T) u z :=
  W.covariance (some T.selected) 1 (fun _ => ⟨4,u⟩)
    (WithLp.toLp 2 fun _ => z) (fun _ _ _ => Subsingleton.elim _ _) R

theorem rotate_pair (W : T.StressWardLaws) (R : Ward.Rotation)
    (p : x ∈ WilsonFamily.separated 2) (u v : T.Field 4) :
    two (T:=T) (W.act 4 R u) (W.act 4 R v) (Ward.rotated R x) = two (T:=T) u v x := by
  have h := W.covariance (some T.selected) 2 ![⟨4,u⟩,⟨4,v⟩] x p R
  refine Eq.trans ?_ h
  unfold two
  congr 1
  funext i
  fin_cases i <;> rfl

theorem center_second (h : T.Reconstructed) (b : T.TraceTest)
    (p : x ∈ WilsonFamily.separated 2) (u : T.Field 4) :
    two (T:=T) u T.centeredTrace x = two (T:=T) u T.stressTrace x -
      vacuumValue T * onePoint (T:=T) u (x 0) := by
  rw [flip h _ _ p,centered_two b (separated_flip p),← flip h _ _ p,
    show Trace.exchange x 1 = x 0 by simp [Trace.exchange]]

theorem rotate_centered (h : T.Reconstructed) (b : T.TraceTest) (W : T.StressWardLaws)
    (R : Ward.Rotation) (p : x ∈ WilsonFamily.separated 2)
    (q : Ward.rotated R x ∈ WilsonFamily.separated 2) (u : T.Field 4) :
    two (T:=T) (W.act 4 R u) T.centeredTrace (Ward.rotated R x) =
    two (T:=T) u T.centeredTrace x := by
  have a := rotate_pair W R p u T.stressTrace
  rw [invariant W R] at a
  rw [center_second h b q,center_second h b p,a,
    show Ward.rotated R x 0 = rot R (x 0) from rfl,rotate_one W R]

theorem rotate_place (R : Ward.Rotation) (z : Spacetime) :
    Ward.rotated R (placeFirst z) = placeFirst (rot R z) := by
  apply unpack.injective
  change (rot R z,rot R 0) = (rot R z,0)
  rw [map_zero]

theorem covariance (h : T.Reconstructed) (b : T.TraceTest) (a : TableLaws T)
    (W : T.StressWardLaws) : WardRadial.Covariant (G T) := by
  intro z p R i j
  have v : rot R z ≠ 0 := norm_pos_iff.mp (by rw [rot_norm]; exact norm_pos_iff.mpr p)
  have u := placeFirst_separated v
  have y := rotate_centered h b W R (placeFirst_separated p) (by rwa [rotate_place]) (T.stress i j)
  rw [rotate_place,W.tensor] at y
  obtain ⟨L,e⟩ := left_linear a u T.centeredTrace
  unfold G
  rw [← y,e]
  simp only [map_sum,map_smul,smul_eq_mul,Complex.re_sum,Complex.re_ofReal_mul,e]

end
end WilsonPublicCheck.Stress

#print axioms WilsonPublicCheck.Stress.rotate_one
#print axioms WilsonPublicCheck.Stress.rotate_pair
#print axioms WilsonPublicCheck.Stress.center_second
#print axioms WilsonPublicCheck.Stress.rotate_centered
#print axioms WilsonPublicCheck.Stress.rotate_place
#print axioms WilsonPublicCheck.Stress.covariance
