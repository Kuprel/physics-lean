import checks.CheckSparseRay
import math.HalfPlaneLaplace

/-!
# Common translations on a phase boundary

In any phase, moving every test function by the same spacetime
translation preserves the full vacuum expectation. The displacements
in a tested analytic ray can therefore be recentered.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open SchwartzMoves

variable {n : ℕ}

theorem vacuum_moves {H : HilbertSpace} {L : FieldLabels} (B : WightmanTheory H L)
    (a : B.Axioms) (p : ∀ z v, B.poincare.onLabels (B.poincare.pureTranslation z) v = v)
    (w : FieldWord L) (z : Spacetime) :
    expectation B (moveWord B z w) = expectation B w := by
  let U := B.translations
  let F : H.carrier →ₗᵢ[ℂ] H.carrier := ⟨(U.operator z).toLinearMap,U.unitary z⟩
  have e : U.operator z B.fields.vacuum.val = B.fields.vacuum.val := by
    rw [← B.translationCompatibility]
    exact a.w2.vacuumInvariant _
  have b : ⟪U.operator z B.fields.vacuum.val,U.operator z (B.fields.vector w).val⟫_ℂ =
      expectation B w := F.inner_map_map _ _
  rw [e,translation_word B a p] at b
  exact b

theorem common_move (A : Phases T) (x : T.Character) (v : Fin n → T.labels.carrier)
    (f : Fin n → YangMills.TestFunction) (z : Spacetime) :
    (A.phaseTheory x).2.fields.vacuumExpectation v (fun i => SchwartzMoves.move z (f i)) =
      (A.phaseTheory x).2.fields.vacuumExpectation v f := by
  let B := (A.phaseTheory x).2
  have p (q : YangMills.TestFunction) :
      B.poincare.onTests (B.poincare.pureTranslation z) q = SchwartzMoves.move z q := by
    apply SchwartzMap.ext
    intro u
    rw [B.poincare.pullback,(B.poincare.translationCoordinates _).1,
      (B.poincare.translationCoordinates _).2,inv_one]
    rfl
  have e := vacuum_moves B (A.source x).axioms (A.source x).translations
    (List.ofFn fun i => (v i,f i)) z
  simp only [moveWord,List.map_ofFn,Function.comp_def,p] at e
  exact e

def offset (n : ℕ) (z : Spacetime) : Points n := WithLp.toLp 2 (fun _ => z)

theorem times_move (a b : Spacetime) (f : YangMills.TestFunction) :
    SchwartzMoves.move a (SchwartzMoves.move b f) = SchwartzMoves.move (a+b) f := by
  apply SchwartzMap.ext
  intro x
  exact congrArg f (sub_sub x a b)

theorem tensor_move (f : Fin n → YangMills.TestFunction) (q : JointTest n)
    (e : ∀ p, q p = tensorTest f p) (b : Spacetime) (p : Points n) :
    SchwartzMoves.move (offset n b) q p = tensorTest (fun i => SchwartzMoves.move b (f i)) p := by
  change q (p - offset n b) = _
  rw [e]
  rfl

theorem displaced (y : Fin n → ℝ) (a t : ℝ) (b : Spacetime)
    (f : Fin n → YangMills.TestFunction) :
    (fun i => SchwartzMoves.move (t • WilsonTime.along (y i + a)) (SchwartzMoves.move b (f i))) =
    fun i => SchwartzMoves.move (b + WilsonTime.along (t*a)) (SchwartzMoves.move (t • WilsonTime.along (y i)) (f i)) := by
  funext i
  rw [times_move,times_move,along_scale,along_scale,mul_add]
  have w : WilsonTime.along (t*y i + t*a) =
      WilsonTime.along (t*y i) + WilsonTime.along (t*a) := PiLp.single_add _ _
  rw [w]
  congr 1
  abel

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.vacuum_moves
#print axioms WilsonPublicCheck.Sparse.common_move
#print axioms WilsonPublicCheck.Sparse.offset
#print axioms WilsonPublicCheck.Sparse.times_move
#print axioms WilsonPublicCheck.Sparse.tensor_move
#print axioms WilsonPublicCheck.Sparse.displaced
