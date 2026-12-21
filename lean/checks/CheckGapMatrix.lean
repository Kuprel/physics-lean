import checks.CheckGapWord
import checks.CheckGapDistance

/-!
# A separated derivative is a difference of charge matrix elements

Locality also bounds the two mixed vectors without the norms of
unbounded operators.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open WilsonTime
variable {A A' B B' Q : Op T} {d : ℝ}

def size (T : Hierarchy C) (A A' : Op T) :=
  Real.sqrt (‖create T (A'*A)‖ * ‖create T (A*A')‖)

theorem mixed (u : Paired T A A') (v : Paired T B B') (j : Commute (A*A') B) :
    ‖create T (A'*B)‖ ≤ Real.sqrt (‖create T (B'*B)‖ * ‖create T (A*A')‖) := by
  have e : ⟪create T (A'*B),create T (A'*B)⟫_ℂ =
      ⟪create T (B'*B),create T (A*A')⟫_ℂ := by
    unfold create
    simp only [Module.End.mul_apply]
    rw [u.symm,v.symm]
    have c := DFunLike.congr_fun j.eq T.theory.fields.vacuum
    simp only [Module.End.mul_apply] at c
    rw [c]
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (norm_inner_le_norm (𝕜 := ℂ) _ _)
  rw [← e,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]

theorem mixed_shift (h : T.Reconstructed) (p : Paired T A A')
    (i : LocalOp T d A) (j : LocalOp T d A') (z : Spacetime) (b : d+d ≤ room z) :
    ‖create T (atShift h z A' * A)‖ + ‖create T (A' * atShift h z A)‖ ≤ 2*size T A A' := by
  have u := mixed p (shift_pair h z p) (distant h (i.mul j) i b)
  have v := mixed (shift_pair h z p) p (show Commute (atShift h z A * atShift h z A') A by
    rw [← shift_mul]
    exact (distant h i (i.mul j) b).symm)
  rw [← shift_mul,shift_create,T.theory.translations.unitary] at u v
  rw [two_mul]
  exact add_le_add v u

theorem matrix (p : Paired T A A') (q : Paired T B B') (r : Paired T Q Q)
    (c : Commute Q B) :
    ⟪create T B,create T (delta Q A)⟫_ℂ =
      Complex.I * (⟪create T Q,create T (B'*A)⟫_ℂ - ⟪create T (A'*B),create T Q⟫_ℂ) := by
  have e := DFunLike.congr_fun c.eq T.theory.fields.vacuum
  simp only [Module.End.mul_apply] at e
  simp only [create,delta,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,
    Submodule.coe_smul,Submodule.coe_sub,inner_smul_right,inner_sub_right]
  rw [← r,e,q,p.symm]

def correlation (T : Hierarchy C) (A : Op T) (z : Spacetime) :=
  ⟪create T A,T.theory.translations.operator z (create T A)⟫_ℂ

def speed (T : Hierarchy C) (A : Op T) (z : Spacetime) :=
  deriv (fun t => correlation T A (z+along t)) 0

theorem along_zero : along 0 = 0 := by rw [along_eq 0,zero_smul]

theorem along_addition (s t : ℝ) : along (s+t) = along s + along t := by
  rw [along_eq (s+t),along_eq s,along_eq t,add_smul]

theorem move_back (h : T.Reconstructed) (A : Op T) (z : Spacetime) (t : ℝ) :
    correlation T A (z+along t) =
      ⟪create T (atShift h (-z) A),T.theory.translations.operator (along t) (create T A)⟫_ℂ := by
  rw [correlation,shift_create,← unitary_inner T (-z) (create T A),
    ← ContinuousLinearMap.comp_apply,T.theory.translations.add,neg_add_cancel_left]

theorem correlation_derivative (h : T.Reconstructed) (P : Phases T)
    (j : implements T d Q) (p : Paired T Q Q) {w : Word T} (u : Inside T d w) (z : Spacetime) :
    HasDerivAt (fun t => correlation T (product T w) (z+along t))
      ⟪create T (atShift h (-z) (product T w)),create T (delta Q (product T w))⟫_ℂ 0 := by
  simp_rw [move_back h]
  exact word_derivative h P j p u _

theorem value (h : T.Reconstructed) (P : Phases T)
    (j : implements T d Q) (p : Paired T Q Q) {w : Word T} (u : Inside T d w) (z : Spacetime)
    (c : Commute Q (atShift h (-z) (product T w))) :
    -Complex.I * speed T (product T w) z =
      ⟪create T Q,create T (atShift h (-z) (reversed T w) * product T w)⟫_ℂ -
        ⟪create T (reversed T w * atShift h (-z) (product T w)),create T Q⟫_ℂ := by
  rw [speed,(correlation_derivative h P j p u z).deriv,
    matrix (product_pair h _) (shift_pair h _ (product_pair h _)) p c,← mul_assoc,
    neg_mul,Complex.I_mul_I,neg_neg,one_mul]

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.size
#print axioms WilsonPublicCheck.Charge.mixed
#print axioms WilsonPublicCheck.Charge.mixed_shift
#print axioms WilsonPublicCheck.Charge.matrix
#print axioms WilsonPublicCheck.Charge.correlation
#print axioms WilsonPublicCheck.Charge.speed
#print axioms WilsonPublicCheck.Charge.along_zero
#print axioms WilsonPublicCheck.Charge.along_addition
#print axioms WilsonPublicCheck.Charge.move_back
#print axioms WilsonPublicCheck.Charge.correlation_derivative
#print axioms WilsonPublicCheck.Charge.value
