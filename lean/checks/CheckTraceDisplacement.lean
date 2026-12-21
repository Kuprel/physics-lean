import checks.CheckTracePoint

/-!
# Translating a shrinking test

The normalization of the smooth probe is unchanged under translation.
The physical translation therefore moves its center exactly.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open TraceHeat

theorem probe_translate (z y : Spacetime) (i : ℕ) :
    probe 0 i (y-z) = probe z i y := by
  have a (x : Spacetime) : bump (0:Spacetime) i (x-z) = bump z i x := by
    rw [ContDiffBump.apply,ContDiffBump.apply,sub_zero]
    rfl
  change (bump (0:Spacetime) i).normed volume _ = (bump z i).normed volume _
  rw [ContDiffBump.normed_def,ContDiffBump.normed_def,a,
    ← integral_add_right_eq_self (bump (0:Spacetime) i) (-z)]
  simp_rw [← sub_eq_add_neg,a]

theorem state_sub (T : Hierarchy C) (f g : 𝓢(Spacetime,ℝ)) :
    state T (complexify (f-g)) = state T (complexify f) - state T (complexify g) := by
  have a : complexify (f-g) = complexify f - complexify g := by
    apply SchwartzMap.ext
    intro x
    simp [complexify_eq]
  unfold state
  rw [a,map_sub,LinearMap.sub_apply]
  rfl

theorem state_translate (h : T.Reconstructed) (P : Phases T) (z : Spacetime) (i : ℕ) :
    T.theory.translations.operator z (state T (complexify (probe 0 i))) =
    state T (complexify (probe z i)) := by
  let A := T.theory.poincare
  have a : A.onTests (A.pureTranslation z) (complexify (probe 0 i)) =
      complexify (probe z i) := by
    apply SchwartzMap.ext
    intro x
    rw [A.pullback,(A.translationCoordinates z).1,(A.translationCoordinates z).2,
      inv_one,complexify_eq,complexify_eq,← probe_translate z x i]
    rfl
  let w : Word T := [(label T,complexify (probe 0 i))]
  change T.theory.translations.operator z (T.theory.fields.vector w).val = _
  rw [translation_word T.theory h.axioms (translations_selected P)]
  change state T (A.onTests (A.pureTranslation z) (complexify (probe 0 i))) = _
  rw [a]

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.probe_translate
#print axioms WilsonPublicCheck.Trace.state_sub
#print axioms WilsonPublicCheck.Trace.state_translate
