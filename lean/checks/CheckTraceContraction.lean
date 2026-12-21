import checks.CheckTraceInfrared

/-!
# Sharp contraction after removing the vacuum

Test one bounded spectral multiplier on finite linear combinations of
compactly supported field words. Its value at energy zero is zero and
the square at every strictly positive energy is exp(−E).
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open PointSpectrum Motion Real
variable {H : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel H)

def positiveHeat : Weight Spacetime where
  val p := if 0 < time p then exp (-time p/2) else 0
  meas := by
    have b : Measurable time := by unfold time; fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const b) (by fun_prop) measurable_const
  mem p := by
    split
    · exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩
    exact ⟨le_rfl,zero_le_one⟩

theorem square_heat (p : Spacetime) :
    positiveHeat.val p ^ 2 = if 0 < time p then exp (-time p) else 0 := by
  simp only [positiveHeat]
  split
  · rw [sq,← exp_add]
    congr 1
    ring
  norm_num

def excited (T : Hierarchy C) := (valid T).apply positiveHeat

def compactSpan (T : Hierarchy C) :=
  Submodule.span ℂ {x : T.H.carrier | ∃ w : Word T, CompactWord T w ∧
      x = (T.theory.fields.vector w).val}

def boundOn (T : Hierarchy C) (A B : ℝ) :=
  ∀ v ∈ compactSpan T, A * ‖excited T v‖^2 ≤ B * ‖v‖^2

theorem boundOn.all (h : T.Reconstructed) {A B : ℝ} (b : boundOn T A B) (v : T.H.carrier) :
    A * ‖excited T v‖^2 ≤ B * ‖v‖^2 :=
  closure_minimal (show (compactSpan T : Set T.H.carrier) ⊆
    {x | A * ‖excited T x‖^2 ≤ B * ‖x‖^2} from fun _ u => b _ u)
    (isClosed_le (continuous_const.mul (((valid T).continuous positiveHeat).norm.pow 2))
      (continuous_const.mul (continuous_id.norm.pow 2))) (compact_cyclic h v)

theorem heat_bound (v : M.hierarchy.H.carrier) :
    ‖excited M.hierarchy v‖^2 ≤ exp (-threshold M) * ‖v‖^2 := by
  let D := spectrum M.hierarchy
  let := (valid M.hierarchy).finite v
  have j : ∀ᵐ p ∂D.diag v, time p = 0 ∨ threshold M ≤ time p :=
    (ae_map_iff (show AEMeasurable time _ from D.measurable.aemeasurable)
      ((measurableSet_singleton 0).union measurableSet_Ici)).mp (spectral_bound M v)
  rw [excited,(valid M.hierarchy).integral,← (valid M.hierarchy).total]
  calc
    _ ≤ ∫ _p, exp (-threshold M) ∂D.diag v := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _) ?_
      filter_upwards [j] with p k
      rw [square_heat]
      split
      · exact exp_le_exp.mpr (neg_le_neg (k.resolve_left (by linarith)))
      exact (exp_pos _).le
    _ = _ := by rw [integral_const,smul_eq_mul,mul_comm]

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.positiveHeat
#print axioms WilsonPublicCheck.Trace.square_heat
#print axioms WilsonPublicCheck.Trace.excited
#print axioms WilsonPublicCheck.Trace.compactSpan
#print axioms WilsonPublicCheck.Trace.boundOn
#print axioms WilsonPublicCheck.Trace.boundOn.all
#print axioms WilsonPublicCheck.Trace.heat_bound
