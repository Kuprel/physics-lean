import checks.CheckGapCost
import checks.CheckBoostType
import math.ChargeEstimate

/-!
# Averaging physical local charges along the time axis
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

variable {a m : ℝ}

theorem charge_high (h : T.Reconstructed) (e : excludes T m) (n : ℕ) :
    ∀ᵐ E ∂energyLaw T (create T (charge T 0 n)), m ≤ E := by
  rw [charge_state]
  let v := create T (field T 0 n)
  have u : energyLaw T (centered T v) (Ioo 0 m) = 0 := by
    have b : energyLaw T v (Ioo 0 m) = 0 := e _
    have g : energyLaw T T.theory.fields.vacuum.val (Ioo 0 m) = 0 := by
      rw [Motion.ground h]
      simp
    rw [energyLaw_null_iff measurableSet_Ioo] at b g ⊢
    rw [centered,map_sub,map_smul,b,g,smul_zero,sub_self]
  have p : ∀ᵐ E ∂energyLaw T (centered T v), 0 < E :=
    (ae_map_iff (show AEMeasurable time _ from (spectrum T).measurable.aemeasurable)
      measurableSet_Ioi).mpr (above_zero h (centered_orth h v))
  have y : ∀ᵐ E ∂energyLaw T (centered T v), E ∉ Ioo 0 m := by
    rw [ae_iff,show {E | ¬ E ∉ Ioo 0 m} = Ioo 0 m by ext; simp]
    exact u
  filter_upwards [p,y] with E j k
  exact le_of_not_gt fun l => k ⟨j,l⟩

theorem continuous_axis_move : Continuous along := by
  rw [show along = fun t => t • along 1 from funext along_eq]
  fun_prop

theorem charge_continuous (h : T.Reconstructed) (P : Phases T) (n : ℕ) :
    Continuous fun s => create T (charge T s n) := by
  have e : (fun s => create T (charge T s n)) = fun s =>
      T.theory.translations.operator (along s) (create T (charge T 0 n)) :=
    funext fun s => charge_moves h P s n
  rw [e]
  exact (T.theory.translations.stronglyContinuous _).comp continuous_axis_move

theorem axis_pair (h : T.Reconstructed) (v : T.H.carrier) (s t : ℝ) :
    ⟪T.theory.translations.operator (along s) v,T.theory.translations.operator (along t) v⟫_ℂ =
      charFun (energyLaw T v) (t-s) := by
  have e : along s + along (t-s) = along t := by
    rw [along_eq s,along_eq (t-s),← add_smul,add_sub_cancel,along_eq t]
  change _ = charFun (marginal T.theory v) _
  rw [characteristic h.axioms,← unitary_inner T (along s) v,
    ← ContinuousLinearMap.comp_apply,T.theory.translations.add,e]

theorem charge_difference (h : T.Reconstructed) (P : Phases T) (e : excludes T m)
    (p : 0 < a) (k : a < m) (l : 0 ≤ R) (n : ℕ) (v w : T.H.carrier) {z : ℂ}
    (b : ∀ s : ℝ, |s| ≤ R →
      z = ⟪create T (charge T s n),v⟫_ℂ - ⟪w,create T (charge T s n)⟫_ℂ) :
    normalization a R * ‖z‖ ≤ 2*Real.pi*(2*((2*(n:ℝ))^3 * cost T))*(‖v‖+‖w‖) := by
  let ν := energyLaw T (create T (charge T 0 n))
  have : IsFiniteMeasure ν := by unfold ν energyLaw; infer_instance
  have j (s t : ℝ) : ⟪create T (charge T s n),create T (charge T t n)⟫_ℂ =
      charFun ν (t-s) := by
    rw [charge_moves h P s,charge_moves h P t,axis_pair h]
  refine (commutator (charge_continuous h P n) j p ((charge_high h e n).mono
    fun _ w => k.trans_le w) l v w b).trans ?_
  gcongr
  exact norm_charge h P n

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.charge_high
#print axioms WilsonPublicCheck.Charge.continuous_axis_move
#print axioms WilsonPublicCheck.Charge.charge_continuous
#print axioms WilsonPublicCheck.Charge.axis_pair
#print axioms WilsonPublicCheck.Charge.charge_difference
