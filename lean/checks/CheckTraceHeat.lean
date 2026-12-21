import checks.CheckTraceVector

/-!
# The smeared selected trace has its physical energy law

Only the right insertion moves. The real boundary comes from the
Wightman state and the positive imaginary height comes from the same
selected phase. No invariant-mass representation is assumed.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

abbrev labels (T : Hierarchy C) := fun _ : Fin 2 => label T
abbrev pairTags (T : Hierarchy C) : Fin 2 → T.Tag := fun _ => ⟨4,T.centeredTrace⟩

def wave (P : Phases T) (r : ℝ) (x : Points 2) :=
  (P.source T.selected).wave 2 (complexShift r (stepTime 1) x) (spatialPoints x) (labels T)

abbrev surface (P : Phases T) := (P.source T.selected).surface 2 (labels T)

theorem steps : StrictMono (stepTime 1 (n := 2)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [stepTime] at *

theorem regular (h : T.Reconstructed) (P : Phases T) :
    TemperedRay.Law (wave P) (velocities (stepTime 1)) (surface P) := by
  obtain ⟨v,e⟩ := h.represents (⟨4,T.centeredTrace⟩ : T.Tag)
  have eq : labels T = Sparse.fields T (fun _ : Fin 2 => v) := by
    funext i
    exact (congrArg (fun z : T.Tag => T.toLabel z.1 z.2) e).symm
  unfold wave surface
  rw [eq]
  exact Sparse.ray_law P T.selected _ _ steps

theorem product_boundary (P : Phases T) (f : YangMills.TestFunction)
    (q : JointTest 2) (e : ∀ x, q x = tensorTest (tests f) x) (t : ℝ) :
    surface P (SchwartzMoves.move (t • velocities (stepTime 1)) q) =
      T.theory.fields.vacuumExpectation (labels T) (shiftedTests 1 t (tests f)) := by
  obtain ⟨l,b,a⟩ := (P.source T.selected).tensor _ (labels T) (shiftedTests 1 t (tests f))
  have g : SchwartzMoves.move (t • velocities (stepTime 1)) q = l :=
    SchwartzMap.ext fun x => (move_tensor _ _ e _ _ x).trans (b x).symm
  rw [g,surface,a,P.selectedTheory]

theorem tensor_formula (h : T.Reconstructed) (b : T.TraceTest) (P : Phases T)
    (f : YangMills.TestFunction) {r : ℝ} (p : 0 < r) :
    (∫ x, wave P r x * tensorTest (tests f) x) = (TraceHeat.value (law T f) r : ℂ) := by
  have := law_finite T f
  obtain ⟨q,e,_⟩ := (P.source T.selected).tensor _ (labels T) (tests f)
  have a := regular h P
  have v := TraceHeat.recover ((law_positive h b f).mono (fun _ k => k.le)) (a.tested q)
    (fun z hz => by
      have t := a.boundary q z hz
      rw [product_boundary P f q e] at t
      unfold labels at t
      rw [expectation_shift h P] at t
      exact t) p
  simpa only [TemperedRay.pair,zero_smul,add_zero,e] using v

theorem smeared (h : T.Reconstructed) (b : T.TraceTest) (P : Phases T)
    (f : YangMills.TestFunction) {r : ℝ} (p : 0 < r) :
    (∫ x, wave P r x * (star (f (x 0)) * f (x 1))) = (TraceHeat.value (law T f) r : ℂ) := by
  rw [← tensor_formula h b P f p]
  apply integral_congr_ae
  filter_upwards with x
  rw [tensorTest,Fin.prod_univ_two]
  rfl

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.labels
#print axioms WilsonPublicCheck.Trace.pairTags
#print axioms WilsonPublicCheck.Trace.wave
#print axioms WilsonPublicCheck.Trace.surface
#print axioms WilsonPublicCheck.Trace.steps
#print axioms WilsonPublicCheck.Trace.regular
#print axioms WilsonPublicCheck.Trace.product_boundary
#print axioms WilsonPublicCheck.Trace.tensor_formula
#print axioms WilsonPublicCheck.Trace.smeared
