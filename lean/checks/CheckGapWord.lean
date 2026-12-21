import checks.CheckGapDerivative
import checks.CheckGapOrbit
import math.ChargePairing

/-!
# Time derivatives of compactly supported words

Use a strong derivative for the test vector obtained from the first
adjoint field and a weak derivative for the remaining product. The
field operators on the common domain need no bounded extension.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open ChargeDecay TraceHeat WilsonTime Metric
open scoped ContDiff
variable {d R s : ℝ} {n : ℕ}

variable {Q A B : Op T}

def delta (Q A : Op T) : Op T := Complex.I • (Q*A - A*Q)

theorem delta_paired (p : Paired T Q Q) (k : Paired T A B) :
    Paired T (delta Q A) (delta Q B) := by
  intro v w
  simp only [delta,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,
    Submodule.coe_smul,Submodule.coe_sub,inner_smul_left,inner_smul_right,Complex.conj_I,
    inner_sub_left,inner_sub_right]
  rw [p,k,k,p]
  ring

theorem delta_product (Q A B : Op T) :
    delta Q (A*B) = delta Q A * B + A * delta Q B := by
  rw [delta,delta,delta,smul_mul_assoc,mul_smul_comm,← smul_add]
  congr 1
  simp only [sub_mul,mul_sub,mul_assoc,sub_add_sub_cancel]

theorem word_step (p : Paired T Q Q) (k : Paired T A B) (D : Op T)
    (v : T.theory.fields.domain) :
    ⟪(delta Q B v).val,create T D⟫_ℂ + ⟪(B v).val,create T (delta Q D)⟫_ℂ =
    ⟪v.val,create T (delta Q (A*D))⟫_ℂ := by
  unfold create
  rw [(delta_paired p k.symm),k.symm,delta_product,
    LinearMap.add_apply,Submodule.coe_add,inner_add_right]
  rfl

theorem word_derivative (h : T.Reconstructed) (P : Phases T)
    (j : implements T d Q) (p : Paired T Q Q) {w : Word T} (u : Inside T d w)
    (v : T.theory.fields.domain) :
    HasDerivAt (fun t => ⟪v.val,T.theory.translations.operator (along t)
      (create T (product T w))⟫_ℂ) ⟪v.val,create T (delta Q (product T w))⟫_ℂ 0 := by
  induction w generalizing v with
  | nil =>
    have b (t : ℝ) : T.theory.translations.operator (along t) (create T (product T [])) =
        T.theory.fields.vacuum.val := congrArg Subtype.val (move_vacuum h _)
    have a : delta Q (product T []) = 0 := by simp [product,delta]
    simp_rw [b,a]
    simpa [create] using hasDerivAt_const (0:ℝ) ⟪v.val,T.theory.fields.vacuum.val⟫_ℂ
  | cons x w ih =>
    obtain ⟨a,m⟩ := x
    let F := T.theory.fields.field
    let X := F a m
    let Y := F (T.theory.adjointLabel a) (conjugateTest m)
    have k : Paired T X Y := h.axioms.w1.adjoint _ _
    let V (t : ℝ) := (F (T.theory.adjointLabel a) (shifted (conjugateTest m) t) v).val
    let W (t : ℝ) := T.theory.translations.operator (along t) (create T (product T w))
    have e₀ : V 0 = (Y v).val := by unfold V; rw [shifted_zero]
    have e₁ : W 0 = create T (product T w) := by
      unfold W
      rw [along_eq 0,zero_smul,T.theory.translations.identity,ContinuousLinearMap.id_apply]
    have b : HasDerivAt V (delta Q Y v).val 0 := by
      have a₁ : tsupport (conjugateTest m) ⊆ tsupport m :=
        tsupport_comp_subset (g := starRingEnd ℂ) (map_zero _) m
      have m₁ : tsupport m ⊆ region d := u (a,m) List.mem_cons_self
      have e : delta Q Y = F (T.theory.adjointLabel a) (dt (conjugateTest m)) :=
        j _ _ (a₁.trans m₁)
      rw [e]
      exact field_derivative h _ _ _
    have c : Continuous W := (T.theory.translations.stronglyContinuous _).comp continuous_axis_move
    have r : HasDerivAt (fun t => ⟪V 0,W t⟫_ℂ)
        ⟪(Y v).val,create T (delta Q (product T w))⟫_ℂ 0 := by
      rw [e₀]
      exact ih (fun z hz => u z (List.mem_cons_of_mem _ hz)) _
    have y := weak_pair b c r
    rw [e₁,word_step p k] at y
    rw [product]
    have l (t : ℝ) :
        ⟪v.val,T.theory.translations.operator (along t) (create T (X * product T w))⟫_ℂ =
        ⟪V t,W t⟫_ℂ := by
      change ⟪v.val,T.theory.translations.operator (along t)
        (T.theory.fields.field a m (product T w T.theory.fields.vacuum)).val⟫_ℂ = _
      rw [pull_field h P]
      have k' : Paired T (F a (shifted m t))
          (F (T.theory.adjointLabel a) (shifted (conjugateTest m) t)) := by
        rw [← shift_adjoint]
        exact h.axioms.w1.adjoint _ _
      exact (k'.symm _ _).symm
    exact (show (fun t => ⟪v.val,T.theory.translations.operator (along t)
      (create T (X * product T w))⟫_ℂ) = (fun t => ⟪V t,W t⟫_ℂ) from funext l).symm ▸ y

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.delta
#print axioms WilsonPublicCheck.Charge.delta_paired
#print axioms WilsonPublicCheck.Charge.delta_product
#print axioms WilsonPublicCheck.Charge.word_step
#print axioms WilsonPublicCheck.Charge.word_derivative
