import checks.CheckTraceMass
import math.MassCooling

/-!
# Three common times for the spectral window and the scalar trace

Each compactly smeared field word gives a physical energy law.
Its time differences test the open interval below the proposed mass.
The spatially integrated trace at the same times tests visibility
and isolation above that mass.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open MassLaplace Real

def wordData (T : Hierarchy C) (w : Word T) :=
  observations (TraceHeat.value (energyLaw T (T.theory.fields.vector w).val))

theorem word_law (h : T.Reconstructed) (w : Word T) :
    let μ := energyLaw T (T.theory.fields.vector w).val
    LaplaceTests.Represents (TraceHeat.value μ) μ := by
  have a := energy_law_nonnegative h (T.theory.fields.vector w).val
  exact ⟨a,fun _ p => TraceHeat.finite a p.le,fun _ _ => rfl⟩

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) {m η : ℝ}

def tested (m : ℝ) (n : ℕ) :=
  ∀ w : Word M.hierarchy, CompactWord M.hierarchy w →
    cools (exp (-m)) (wordData M.hierarchy w) n

def scalarData := observations (RadialTrace.reading M.tracePair)

theorem tests_of_gap (d : Disjoint M.spectrum (Ioo 0 m)) (n : ℕ) : tested M m n :=
  fun w a => cools_all (word_law M.properties.1 w)
    ((compact_gap_window M.properties.1 isOpen_Ioo).mp d w a) n

theorem gap_of_tests (k : ∃ᶠ n in atTop, tested M m n) :
    Disjoint M.spectrum (Ioo 0 m) :=
  (compact_gap_window M.properties.1 isOpen_Ioo).mpr fun w a =>
    cools_window (word_law M.properties.1 w) (k.mono fun _ b => b w a)

def windows (m η : ℝ) (n : ℕ) :=
  tested M m n ∧ three (exp (-m)) (exp (-(m+η))) (scalarData M) n

theorem windows_iff (d : 0 < η) :
    (∃ᶠ n in atTop, windows M m η n) ↔
      Disjoint M.spectrum (Ioo 0 m) ∧ isolated (mass M) m η := by
  constructor
  · intro k
    have a := gap_of_tests M (k.mono fun _ v => v.1)
    exact ⟨a,(three_iff (mass_reading M) (gap_support M a) d).mpr (k.mono fun _ v => v.2)⟩
  rintro ⟨a,p⟩
  exact ((three_iff (mass_reading M) (gap_support M a) d).mp p).mono fun n u =>
    ⟨tests_of_gap M a n,u⟩

theorem window_criterion :
    UnsolvedTargets.lightestScalarGlueball (fun N : MatchedModel G => N.spectrum) mass ↔
      ∃ N : MatchedModel G, ∃ m η : ℝ, 0 < m ∧ 0 < η ∧ ∃ᶠ n in atTop, windows N m η n := by
  rw [mass_criterion]
  constructor
  · rintro ⟨N,m,η,p,d,a,q⟩
    exact ⟨N,m,η,p,d,(windows_iff N d).mpr
      ⟨a,(MassProfile.test_iff (mass_samples N) p d).mpr q⟩⟩
  rintro ⟨N,m,η,p,d,k⟩
  obtain ⟨a,q⟩ := (windows_iff N d).mp k
  exact ⟨N,m,η,p,d,a,(MassProfile.test_iff (mass_samples N) p d).mp q⟩

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.wordData
#print axioms WilsonPublicCheck.Trace.word_law
#print axioms WilsonPublicCheck.Trace.tested
#print axioms WilsonPublicCheck.Trace.scalarData
#print axioms WilsonPublicCheck.Trace.tests_of_gap
#print axioms WilsonPublicCheck.Trace.gap_of_tests
#print axioms WilsonPublicCheck.Trace.windows
#print axioms WilsonPublicCheck.Trace.windows_iff
#print axioms WilsonPublicCheck.Trace.window_criterion
