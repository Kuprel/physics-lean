import math.MeasurableClock

/-!
# Reducing clock measurements to finite bases

For finite dimensional spaces, every spanning family of states and
linear forms contains a pair of bases. For a group of state-preserving
changes, measurability on those bases is equivalent to continuity of
all the observable readings.
-/
namespace Theory.Clock
open Set ModelOperations Submodule
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (O : Operations V)

theorem finite_probes (sp : span ℝ O.states = ⊤) (st : span ℝ O.effects = ⊤) :
    ∃ (P : Finset V) (T : Finset (Module.Dual ℝ V)),
      (P : Set V) ⊆ O.states ∧ (T : Set (Module.Dual ℝ V)) ⊆ O.effects ∧
      span ℝ (P : Set V) = ⊤ ∧ span ℝ (T : Set (Module.Dual ℝ V)) = ⊤ ∧
      P.card = Module.finrank ℝ V ∧ T.card = Module.finrank ℝ V := by
  obtain ⟨P,hP,nP,sP,_⟩ := exists_finset_span_eq_linearIndepOn ℝ O.states
  obtain ⟨T,hT,nT,sT,_⟩ := exists_finset_span_eq_linearIndepOn ℝ O.effects
  refine ⟨P,T,hP,hT,sP.trans sp,sT.trans st,?_,?_⟩
  · rw [sp, finrank_top] at nP
    exact nP
  · rw [st, finrank_top, Subspace.dual_finrank_eq] at nT
    exact nT

/-- Continuity follows by using a basis of the given states. -/
theorem continuous_of_measurable (sp : span ℝ O.states = ⊤) (st : span ℝ O.effects = ⊤)
    (g : ℝ → O.changesˣ) (law : ∀ s t, g (s+t) = g s * g t)
    (meas : ∀ x : V, ∀ e : Module.Dual ℝ V, Measurable fun t => e (operator O (g t) x))
    (x : V) (e : Module.Dual ℝ V) (he : e ∈ O.effects) :
    Continuous fun t => e (operator O (g t) x) := by
  classical
  obtain ⟨f,hf,sf,ind⟩ := exists_fun_fin_finrank_span_eq ℝ O.states
  let b := Module.Basis.mk ind (show ⊤ ≤ span ℝ (Set.range f) by rw [sf,sp])
  have hb : ∀ i, b i ∈ O.states := by simpa [b] using hf
  exact continuous_readings O b hb st g law x (fun a _ => meas x a) he

end
end Theory.Clock
