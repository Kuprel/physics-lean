import checks.CheckWardRotation

/-!
# The selected stress and centered trace satisfy the radial conservation law

The grade-five derivative insertion is summed before taking the real
part. Multilinearity in the common physical labels turns the sum into
the divergence of the same stress tensor as in the trace.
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

open scoped ContDiff

def pair (T : Hierarchy C) (i j : Axis) : Fin 2 → T.Tag :=
  ![⟨4,T.stress i j⟩,⟨4,T.centeredTrace⟩]

theorem smooth_pair (h : T.Reconstructed) (p : z ≠ 0) (i j : Axis) :
    ContDiffAt ℝ ∞ (T.correlation (some T.selected) (pair T i j)) (placeFirst z) :=
  (h.smooth _ _).contDiffAt ((WilsonFamily.separated 2).isOpen.mem_nhds (placeFirst_separated p))

theorem entry_smooth (h : T.Reconstructed) (p : z ≠ 0) (i j : Axis) :
    ContDiffAt ℝ 2 (fun w => G T w i j) z := by
  have c : ContDiffAt ℝ ∞ (fun w => G T w i j) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z
      ((smooth_pair h p i j).comp z placeFirst.contDiff.contDiffAt)
  exact c.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

/-- The chain rule for general normed spaces. Lean needs too long for it directly on `Points 2`. -/
theorem real_chain {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : X →L[ℝ] Y) (f : Y → ℂ) (y : X)
    (h : DifferentiableAt ℝ f (P y)) (v : X) :
    fderiv ℝ (Complex.reCLM ∘ f ∘ P) y v = (fderiv ℝ f (P y) (P v)).re := by
  rw [(Complex.reCLM.hasFDerivAt.comp y (h.hasFDerivAt.comp y P.hasFDerivAt)).fderiv]
  rfl

theorem derivative (h : T.Reconstructed) (W : T.StressWardLaws) (p : z ≠ 0) (i : Axis) :
    WardRadial.partialEntry (G T) i z =
      (T.correlation (some T.selected)
        ![⟨5,W.derivative 4 i (T.stress i timeAxis)⟩,⟨4,T.centeredTrace⟩] (placeFirst z)).re := by
  let v : Fin 1 → T.Tag := fun _ => ⟨4,T.centeredTrace⟩
  have e (u : T.Tag) : Fin.cons (α:=fun _ => T.Tag) u v = ![u,⟨4,T.centeredTrace⟩] := by
    funext j
    fin_cases j <;> rfl
  have a := W.derivativeInsertion (some T.selected) 4 i (T.stress i timeAxis)
    (placeFirst z) (placeFirst_separated p) v
  rw [e,e] at a
  have d := (smooth_pair h p i timeAxis).differentiableAt (by simp)
  change fderiv ℝ (Complex.reCLM ∘ T.correlation (some T.selected) (pair T i timeAxis) ∘
    placeFirst) z (axis i) = _
  rw [real_chain placeFirst _ z d,placeFirst_eq (axis i)]
  exact congrArg Complex.re a.symm

theorem divergence (h : T.Reconstructed) (a : TableLaws T)
    (W : T.StressWardLaws) (p : z ≠ 0) :
    ∑ i, WardRadial.partialEntry (G T) i z = 0 := by
  obtain ⟨L,e⟩ := first_linear a (placeFirst_separated p) T.centeredTrace
  have u (i : Axis) : WardRadial.partialEntry (G T) i z =
      (L (T.toLabel 5 (W.derivative 4 i (T.stress i timeAxis)))).re := by
    rw [derivative h W p]
    exact congrArg Complex.re (e ⟨5,_⟩)
  simp only [u,← Complex.re_sum,← map_sum,W.divergence,map_zero,Complex.zero_re]

theorem conserved (h : T.Reconstructed) (b : T.TraceTest) (a : TableLaws T)
    (W : T.StressWardLaws) : WardRadial.Conserved (G T) :=
  ⟨covariance h b a W,fun _ p => entry_smooth h p,fun _ p => divergence h a W p⟩

end
end WilsonPublicCheck.Stress

#print axioms WilsonPublicCheck.Stress.pair
#print axioms WilsonPublicCheck.Stress.smooth_pair
#print axioms WilsonPublicCheck.Stress.entry_smooth
#print axioms WilsonPublicCheck.Stress.derivative
#print axioms WilsonPublicCheck.Stress.divergence
#print axioms WilsonPublicCheck.Stress.conserved
