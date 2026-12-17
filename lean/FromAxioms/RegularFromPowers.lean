import FromAxioms.RegularCocycles
import FromAxioms.BoostReduction

/-!
# Midpoint convexity from local relative powers

The second smoothing supplies the early boost derivative, so the
left entropy can be recovered directly. Complementary translation
moments follow from the paired estimate.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open CutEntropy MeasureTheory Filter
open scoped InnerProductSpace ClosedSubmodule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : ℝ → VonNeumannAlgebra H} {A : Motion H} {a x : H} {h : ℝ}

theorem midpoint_of_powers (powers : ∀ t x, ‖x‖ = 1 → Factors A (N t) a x t)
    (c : Inclusion A N a) (law : ∀ x, TranslationLaw A.Z x)
    (cont : ∀ x, Continuous (fun t => A.Z t x)) (vac : ∀ t, A.Z t a = a)
    (y : States H) (hh : 0 ≤ h) (back : A.Backward (N (-h))) (F : Stone.Flow H)
    (f : ∀ s, F.U s = A.about (-h) s) (fix : ∀ s, F.U s a = a)
    (pres : ∀ s, carries (F.U s) (N (-h)) (N (-h))) (i : FiniteAt (N (-h)) a y.val) :
    2 * relative (N 0) a y.val ≤ relative (N (-h)) a y.val + relative (N h) a y.val := by
  apply Approximable.midpoint (H:=H) (D:=fun t => relative (N t) a y.val)
  apply boost_reduction (A:=A) (N:=N) c.inc _ c.unit c.cyc cont vac y hh back F f fix pres i
  rintro w ⟨T,r⟩ b E hE
  have d := FiniteAt.prepared c.unit (c.cyc (-h)) w T r
  have l := (powers (-h) w.val w.property).complete_left d hE
  obtain ⟨_,e⟩ := (law w.val).energy b
  refine ⟨_,regular_of_energies powers c hh w.property d l e (fun s => ?_)⟩
  let p := powers 0 w.val w.property
  have a₁ : LinearOrbit A.Z (p.U s (p.V s w.val)) := by
    rw [← p.product,A.at_zero]
    exact boost_linear b s
  exact paired_energy ((p.localU s).commutes (p.localV s))
    (actsIn.future c.back (p.localU s) (p.localV s)) b a₁ (law _) (law _)

end
end FromAxioms.RelativeGraph
